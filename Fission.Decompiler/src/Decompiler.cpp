#include "Decompiler.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Analysis/ConstantPropagation.hpp"
#include "Analysis/RobloxTypeInferer.hpp"
#include "Luau/Bytecode.h"
#include "Luau/Parser.h"
#include "Rewriters/AttributeRenamer.hpp"
#include "Rewriters/ChildLookupRenamer.hpp"
#include "Rewriters/ClassMethodRewriter.hpp"
#include "Rewriters/ConditionFolder.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "Rewriters/ConstantConditionFolder.hpp"
#include "Rewriters/ConstructorResultRenamer.hpp"
#include "Rewriters/BoolStoreFolder.hpp"
#include "Rewriters/DeadArmPruner.hpp"
#include "Rewriters/WriteOnlyLocalEliminator.hpp"
#include "Rewriters/DeadLocalEliminator.hpp"
#include "Rewriters/MultipleAssignmentFolder.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/DeepChainSplitter.hpp"
#include "Rewriters/LongIfChainSplitter.hpp"
#include "Rewriters/ExportDeclarationRewriter.hpp"
#include "Rewriters/GetterRenamer.hpp"
#include "Rewriters/GlobalAssignmentRenamer.hpp"
#include "Rewriters/IfChainSimplifier.hpp"
#include "Rewriters/IfExpressionFolder.hpp"
#include "Rewriters/IfExpressionToLogical.hpp"
#include "Rewriters/IfExpressionToStatement.hpp"
#include "Rewriters/InlineRegionMarker.hpp"
#include "Rewriters/KindRenamer.hpp"
#include "Rewriters/LeadingDeclarationSink.hpp"
#include "Rewriters/LengthCountRenamer.hpp"
#include "Rewriters/LocalDeclarationSplitter.hpp"
#include "Rewriters/LocalFusion.hpp"
#include "Rewriters/LoopVariableRenamer.hpp"
#include "Rewriters/LoopVariableWriteFolder.hpp"
#include "Rewriters/NameFieldRenamer.hpp"
#include "Rewriters/ParameterRenamer.hpp"
#include "Rewriters/PcallResultRenamer.hpp"
#include "Rewriters/PropertyRenamer.hpp"
#include "Rewriters/RequireRenamer.hpp"
#include "Rewriters/ReverseFieldRenamer.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "Rewriters/ScopeBlockFlattener.hpp"
#include "Rewriters/ScopeBlockIntroducer.hpp"
#include "Rewriters/SelfAssignmentEliminator.hpp"
#include "Rewriters/ShadowRenamer.hpp"
#include "Rewriters/ShortCircuitChainFolder.hpp"
#include "Rewriters/ShortCircuitFolder.hpp"
#include "Rewriters/TableConstructorRebuilder.hpp"
#include "Rewriters/WhileTrueRepeatRewriter.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/AstJsonSerializer.hpp"

#include <libassert/assert.hpp>

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <format>
#include <fstream>
#include <functional>
#include <future>
#include <iostream>
#include <optional>
#include <ostream>
#include <sstream>
#include <unordered_map>

#ifdef _WIN32
#define NOMINMAX
#define WIN32_LEAN_AND_MEAN
#include <process.h>
#include <windows.h>
#else
#include <pthread.h>
#endif

// A vanilla host cannot resolve Roblox globals, so their presence is what separates a Roblox
// program carried in plain bytecode from stock Luau. Used to keep Roblox-only naming off chunks
// like a bare `require` smoke test while still naming real game scripts.
static bool ProgramUsesRobloxGlobals(const LiftedFunction &function) {
    static constexpr std::string_view kGlobals[] = {
        "game",           "workspace",     "Instance",           "Enum",      "CFrame", "Vector3", "Vector2", "Color3",
        "UDim",           "UDim2",         "BrickColor",         "TweenInfo", "Ray",    "Region3", "Rect",    "NumberRange",
        "NumberSequence", "ColorSequence", "PhysicalProperties",
    };
    const auto isRobloxGlobal = [](std::string_view name) {
        return std::ranges::any_of(kGlobals, [name](std::string_view candidate) { return candidate == name; });
    };
    const auto constantName = [](const LiftedFunction &owner, int32_t index) -> std::string_view {
        if (index < 0 || owner.lpDeserialized == nullptr || static_cast<size_t>(index) >= owner.lpDeserialized->constants.size())
            return {};
        const auto &constant = owner.lpDeserialized->constants[index];
        if (constant.kType != LUA_TSTRING)
            return {};
        return std::get<std::string>(constant.constantData);
    };

    for (const auto &instruction : function.instructions) {
        if (instruction.operation == LiftedOperation::GETGLOBAL && instruction.operands.size() >= 2 &&
            instruction.operands[1].type == LiftedOperandType::ImmediateConstant) {
            if (isRobloxGlobal(constantName(function, instruction.operands[1].value.imm.k)))
                return true;
        } else if (
            instruction.operation == LiftedOperation::GETIMPORT && instruction.operands.size() >= 3 &&
            instruction.operands[2].type == LiftedOperandType::ImmediateAux
        ) {
            const auto aux = instruction.operands[2].value.imm.u;
            const int count = static_cast<int>(aux >> 30);
            if (count >= 1 && isRobloxGlobal(constantName(function, static_cast<int>((aux >> 20) & 1023))))
                return true;
        }
    }
    return std::ranges::any_of(function.subfunctions, [&](const LiftedFunction &subfunction) { return ProgramUsesRobloxGlobals(subfunction); });
}

// True when the chunk declares or binds `name`, which would shadow a library table the generated
// source reads. Reads of the library are not declarations.
static bool StatementsDeclareName(const std::vector<std::shared_ptr<Statement>> &body, std::string_view name);

static bool IdentifierNamed(const std::shared_ptr<Expression> &expression, std::string_view name) {
    const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
    return identifier && identifier->identifier && identifier->identifier->name == name;
}

static bool ExpressionDeclaresName(const std::shared_ptr<Expression> &expression, std::string_view name) {
    if (!expression)
        return false;
    if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
        const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
        if (function->functionName == name)
            return true;
        for (const auto &argument : function->argumentsNames | std::views::values)
            if (argument && IdentifierNamed(argument->argumentName, name))
                return true;
        return function->lpFunctionBody && StatementsDeclareName(function->lpFunctionBody->body, name);
    }
    bool found = false;
    ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || ExpressionDeclaresName(child, name); });
    return found;
}

static bool StatementsDeclareName(const std::vector<std::shared_ptr<Statement>> &body, std::string_view name) {
    for (const auto &statement : body) {
        if (!statement)
            continue;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            if (IdentifierNamed(declaration->identifier, name) || ExpressionDeclaresName(declaration->value, name))
                return true;
            continue;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->functionName == name)
                return true;
            for (const auto &argument : function->argumentsNames | std::views::values)
                if (argument && IdentifierNamed(argument->argumentName, name))
                    return true;
            if (function->lpFunctionBody && StatementsDeclareName(function->lpFunctionBody->body, name))
                return true;
            continue;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            if (IdentifierNamed(loop->loopVariable, name) || ExpressionDeclaresName(loop->startVariable, name) ||
                ExpressionDeclaresName(loop->increaseBy, name) || ExpressionDeclaresName(loop->maxIncreased, name))
                return true;
            if (loop->lpLoopBody && StatementsDeclareName(loop->lpLoopBody->body, name))
                return true;
            continue;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            if (std::ranges::any_of(loop->loopVariables, [&](const std::shared_ptr<Expression> &binding) { return IdentifierNamed(binding, name); }) ||
                ExpressionDeclaresName(loop->generator, name) || ExpressionDeclaresName(loop->state, name) || ExpressionDeclaresName(loop->index, name))
                return true;
            if (loop->body && StatementsDeclareName(loop->body->body, name))
                return true;
            continue;
        }
        default:
            break;
        }
        bool found = false;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            found = found || ExpressionDeclaresName(expression, name);
        });
        if (found)
            return true;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &child) { found = found || StatementsDeclareName(child, name); });
        if (found)
            return true;
    }
    return false;
}

// True when a chunk reaches for Roblox-specific lookup/require contracts. Vanilla hosts treat these
// as implementation-defined, so source-derived names from them must stay off.
static bool ProgramUsesEnvironmentSensitiveCalls(const DeserializedBytecode &bytecode) {
    static constexpr std::string_view kSensitive[] = {
        "require", "GetService", "FindFirstChild", "WaitForChild", "GetAttribute", "FindFirstAncestor", "GetChildren",
    };
    return std::ranges::any_of(bytecode.stringTable, [](const std::string &value) {
        return std::ranges::any_of(kSensitive, [&](std::string_view candidate) { return value == candidate; });
    });
}

static bool StatementsAssignName(const std::vector<std::shared_ptr<Statement>> &body, std::string_view name) {
    const auto targetIsName = [&](const std::shared_ptr<Expression> &target) {
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(target); identifier && identifier->identifier)
            return identifier->identifier->name == name;
        const auto member = NodeCast<MemberExpressionNode>(target);
        if (member && IdentifierNamed(member->table, "_G")) {
            const auto key = AsLiteral<StringLiteralNode>(member->key);
            return key && key->value == name;
        }
        const auto index = NodeCast<IndexExpressionNode>(target);
        if (index && IdentifierNamed(index->left, "_G")) {
            const auto key = AsLiteral<StringLiteralNode>(index->right);
            return key && key->value == name;
        }
        return false;
    };
    for (const auto &statement : body) {
        if (!statement)
            continue;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement); assignment && targetIsName(assignment->left))
            return true;
        if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement); compound && targetIsName(compound->left))
            return true;
        bool found = false;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &child) { found = found || StatementsAssignName(child, name); });
        if (found)
            return true;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            if (found || !expression || expression->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                return;
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            if (function->lpFunctionBody)
                found = StatementsAssignName(function->lpFunctionBody->body, name);
        });
        if (found)
            return true;
    }
    return false;
}

std::string GetIndentation(int indentationLevel) {
    std::string indent(indentationLevel, ' ');
    return indent;
}

std::string FormatIntList(const std::vector<std::uint32_t> &list) {
    if (list.empty())
        return "[]";
    std::stringstream ss;
    ss << "[";
    for (size_t i = 0; i < list.size(); ++i) {
        ss << list[i];
        if (i < list.size() - 1)
            ss << ", ";
    }
    ss << "]";
    return ss.str();
}

void PrintFunctionOntoStream(std::stringstream &stream, int indentationLevel, const AnalyzedFunction &analyzedFunc) {
    LiftedFunction *rawFunc = analyzedFunc.lpLiftedFunction;

    stream << GetIndentation(indentationLevel) << "/* Function Name: '" << rawFunc->name << "' */\n";
    stream << GetIndentation(indentationLevel) << "/* Basic Blocks: " << analyzedFunc.basicBlocks.size() << " */\n";

    // Reverse definitions annotate each instruction with SSA versions and use counts.
    std::unordered_map<const LiftedInstruction *, std::vector<SSARef>> defsByInst;
    for (const auto &[ref, inst] : analyzedFunc.definitionMap)
        defsByInst[inst].push_back(ref);

    for (const auto &block : analyzedFunc.basicBlocks) {
        stream << "\n";
        stream << GetIndentation(indentationLevel + 2) << "BLOCK_" << block.dwBlockId << ":\n";
        stream << GetIndentation(indentationLevel + 4) << "Type: " << BlockTypeToString(block.bType) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Terminator: " << BlockTerminatorToString(block.bTerminator) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Predecessors: " << FormatIntList(block.predecessors) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Successors:   " << FormatIntList(block.successors) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Code:\n";

        if (block.lpHead == nullptr || block.lpTail == nullptr) {
            stream << GetIndentation(indentationLevel + 6) << "<Empty/Error Block>\n";
            continue;
        }

        LiftedInstruction *currentInst = block.lpHead;
        while (true) {
            stream << GetIndentation(indentationLevel + 6) << "_" << currentInst->instructionIndex << ": " << OperationToString(currentInst->operation) << " ";

            for (std::size_t i = 0; i < currentInst->operands.size(); i++) {
                const auto &operand = currentInst->operands[i];
                switch (operand.type) {
                case LiftedOperandType::Register:
                    stream << "R" << std::to_string(operand.value.reg) << "#" << std::to_string(operand.ssaVersion);
                    break;
                case LiftedOperandType::ImmediateNil:
                    stream << "nil";
                    break;
                case LiftedOperandType::ImmediateInteger:
                    stream << std::format("0x{:X}", static_cast<uint32_t>(operand.value.imm.n));
                    break;
                case LiftedOperandType::ImmediateBool:
                    stream << std::format("{}", operand.value.imm.b ? "true" : "false");
                    break;
                case LiftedOperandType::ImmediateConstant:
                    stream << "K" << std::to_string(operand.value.imm.k);
                    break;
                case LiftedOperandType::ImmediateAux:
                    stream << "AUXV_" << std::to_string(operand.value.imm.u);
                    break;
                default:
                    ASSERT(false, "unhandled mapping of operand to text");
                }
                if (i + 1 != currentInst->operands.size())
                    stream << ", ";
            }

            if (currentInst->instructionRemarks)
                stream << " /* " << *currentInst->instructionRemarks << " */";

            // Single-use definitions expose unexpected spill decisions in diagnostic output.
            if (const auto defIt = defsByInst.find(currentInst); defIt != defsByInst.end() && !defIt->second.empty()) {
                stream << " /* SSA def:";
                for (const auto &ref : defIt->second) {
                    const auto ucIt = analyzedFunc.useCounts.find(ref);
                    const int32_t uses = (ucIt != analyzedFunc.useCounts.end()) ? ucIt->second : 0;
                    stream << " R" << std::to_string(ref.regIndex) << "#" << std::to_string(ref.version) << "(uses=" << uses << ")";
                }
                stream << " */";
            }
            // Include call, SETLIST, and RETURN reads not represented by explicit operands.
            if (const auto iuIt = analyzedFunc.implicitUses.find(currentInst); iuIt != analyzedFunc.implicitUses.end() && !iuIt->second.empty()) {
                stream << " /* implicit-use versions: [";
                for (size_t j = 0; j < iuIt->second.size(); ++j) {
                    stream << iuIt->second[j];
                    if (j + 1 != iuIt->second.size())
                        stream << ", ";
                }
                stream << "] */";
            }

            stream << "\n";

            if (currentInst == block.lpTail)
                break;

            currentInst++;
        }
    }

    if (analyzedFunc.innerFunctions.empty())
        stream << "\n" << GetIndentation(indentationLevel) << "/* There are no nested functions inside of this function. */" << "\n";
    else
        stream << "\n" << GetIndentation(indentationLevel) << "/* Functions inside of Function (size: " << analyzedFunc.innerFunctions.size() << ") */" << "\n";

    for (const auto &subfunction : analyzedFunc.innerFunctions)
        PrintFunctionOntoStream(stream, indentationLevel + 4, subfunction);
}

std::string FormatAnalyzedIR(const AnalyzedFunction &func) {
    std::stringstream sstream;

    sstream << "/* Fission IR Viewer */\n";
    sstream << "/* Created by Fission Contributors */\n";
    sstream << GetIndentation(4) << "/* Program Root (Main Procedure/Prototype/Function) */\n";
    PrintFunctionOntoStream(sstream, 4, func);

    return sstream.str();
}

void writefile(const std::filesystem::path &path, const std::string &content) {
    std::ofstream file(path);

    if (!file.is_open())
        return;

    file << content;
    file.close();
}

std::optional<std::string> readfile(const std::filesystem::path &path, const bool isBinary = false) {
    auto mode = std::ios::ate;
    if (isBinary)
        mode |= std::ios::binary;

    std::ifstream file(path, mode);

    if (!file.is_open())
        return std::nullopt;

    std::streamsize size = file.tellg();

    file.seekg(0, std::ios::beg);

    std::string buffer(size, '\0');

    file.read(&buffer[0], size);
    // Trim after CRLF translation or a short read.
    buffer.resize(static_cast<size_t>(file.gcount()));
    return buffer;
}

static std::string FormatDecompilerOptions(DecompilerFlags flags) {
    std::vector<std::string> enabled;
    if ((flags & DecompilerFlags::PrintIR) == DecompilerFlags::PrintIR)
        enabled.emplace_back("PrintIR");
    if ((flags & DecompilerFlags::WriteIRToFile) == DecompilerFlags::WriteIRToFile)
        enabled.emplace_back("WriteIRToFile");
    if ((flags & DecompilerFlags::GenerateIRGraph) == DecompilerFlags::GenerateIRGraph)
        enabled.emplace_back("GenerateIRGraph");
    if ((flags & DecompilerFlags::GenerateSSAIRGraph) == DecompilerFlags::GenerateSSAIRGraph)
        enabled.emplace_back("GenerateSSAIRGraph");
    if ((flags & DecompilerFlags::PrintTimingBreakdown) == DecompilerFlags::PrintTimingBreakdown)
        enabled.emplace_back("PrintTimingBreakdown");
    if ((flags & DecompilerFlags::InferTypes) == DecompilerFlags::InferTypes)
        enabled.emplace_back("InferTypes");
    if ((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR)
        enabled.emplace_back("OptimizeIR");
    if ((flags & DecompilerFlags::InferRobloxTypes) == DecompilerFlags::InferRobloxTypes)
        enabled.emplace_back("InferRobloxTypes");
    if ((flags & DecompilerFlags::AutoNameVariables) == DecompilerFlags::AutoNameVariables)
        enabled.emplace_back("AutoNameVariables");
    if ((flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments)
        enabled.emplace_back("OmitFissionComments");
    if ((flags & DecompilerFlags::RecoverInline) == DecompilerFlags::RecoverInline)
        enabled.emplace_back("RecoverInline");
    if (enabled.empty())
        return "None";

    std::string result = enabled.front();
    for (size_t i = 1; i < enabled.size(); ++i)
        result += ", " + enabled[i];
    return result;
}

static void AddDecompilerOptionsToHeader(ASTFunction &ast, DecompilerFlags flags) {
    if (ast.statements.empty())
        return;
    auto header = NodeCast<CommentNode>(ast.statements.front());
    if (!header)
        return;
    if ((flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments) {
        // `--no-comments` also drops the banner: it is decompiler metadata, not source, and it costs
        // several lines on every chunk.
        if (header->comment.find("Decompiled with the Fission decompiler") != std::string::npos)
            ast.statements.erase(ast.statements.begin());
        return;
    }
    header->comment += "\n    Decompile Options: " + FormatDecompilerOptions(flags);
}

static std::shared_ptr<Expression> MakeTypeAnnotation(const std::string &typeName) {
    return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(typeName));
}

static std::optional<std::string> GetSimpleIdentifierName(const std::shared_ptr<Expression> &expr) {
    if (auto id = NodeCast<IdentifierExpressionNode>(expr); id && id->identifier)
        return id->identifier->name;
    if (auto id = NodeCast<Identifier>(expr))
        return id->name;
    return std::nullopt;
}

static std::optional<std::string> InferExpressionType(const std::shared_ptr<Expression> &expr) {
    if (!expr)
        return std::nullopt;
    if (AsLiteral<NilLiteralNode>(expr))
        return "nil";
    if (AsLiteral<BooleanLiteralNode>(expr))
        return "boolean";
    if (AsLiteral<NumberLiteralNode>(expr) || AsLiteral<IntegerLiteralNode>(expr))
        return "number";
    if (AsLiteral<StringLiteralNode>(expr))
        return "string";
    if (AsLiteral<TableLiteralNode>(expr))
        return "table";
    if (NodeCast<FunctionDeclarationNode>(expr))
        return "((...any) -> ...any)";
    if (auto unary = NodeCast<UnaryExpressionNode>(expr)) {
        if (unary->op == "not ")
            return "boolean";
        if (unary->op == "-" || unary->op == "#")
            return "number";
    }
    if (auto binary = NodeCast<BinaryExpressionNode>(expr)) {
        if (binary->op == "<" || binary->op == ">" || binary->op == "<=" || binary->op == ">=" || binary->op == "==" || binary->op == "~=")
            return "boolean";
        if (binary->op == "..")
            return "string";
        if (binary->op == "+" || binary->op == "-" || binary->op == "*" || binary->op == "/" || binary->op == "//" || binary->op == "%" || binary->op == "^")
            return "number";
    }
    return std::nullopt;
}

struct TypeFact {
    std::vector<std::string> concrete;
    bool sawNil = false;

    void Add(const std::optional<std::string> &type) {
        if (!type)
            return;
        if (*type == "nil") {
            sawNil = true;
            return;
        }
        if (std::ranges::find(concrete, *type) == concrete.end())
            concrete.push_back(*type);
    }

    std::optional<std::string> Resolve() const {
        if (concrete.empty())
            return std::nullopt;
        std::string type = concrete.front();
        for (size_t i = 1; i < concrete.size(); ++i)
            type += " | " + concrete[i];
        if (sawNil)
            type += " | nil";
        return type;
    }
};

using FunctionMap = std::unordered_map<std::string, std::vector<std::shared_ptr<FunctionDeclarationNode>>>;

static void CollectFunctionsFromExpression(const std::shared_ptr<Expression> &expr, FunctionMap &functions);
static void CollectFunctionsFromStatements(const std::vector<std::shared_ptr<Statement>> &stmts, FunctionMap &functions);

static void CollectFunctionsFromExpression(const std::shared_ptr<Expression> &expr, FunctionMap &functions) {
    if (expr && expr->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
        const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(expr);
        if (!fn->functionName.empty())
            functions[fn->functionName].push_back(fn);
        if (fn->lpFunctionBody)
            CollectFunctionsFromStatements(fn->lpFunctionBody->body, functions);
    } else if (expr) {
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { CollectFunctionsFromExpression(child, functions); });
    }
}

static void CollectFunctionsFromStatements(const std::vector<std::shared_ptr<Statement>> &stmts, FunctionMap &functions) {
    for (const auto &stmt : stmts) {
        if (stmt && stmt->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(stmt);
            CollectFunctionsFromExpression(fn, functions);
            continue;
        }
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { CollectFunctionsFromExpression(expr, functions); });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) { CollectFunctionsFromStatements(body, functions); });
    }
}

using InferenceFacts = std::unordered_map<FunctionDeclarationNode *, std::vector<TypeFact>>;

static void AddIdentifierUseFact(const std::shared_ptr<Expression> &expr, const std::string &argName, const std::string &type, TypeFact &fact) {
    auto ident = GetSimpleIdentifierName(expr);
    if (ident && *ident == argName)
        fact.Add(type);
}

static void CollectBodyUseFactsFromExpression(const std::shared_ptr<Expression> &expr, const std::string &argName, TypeFact &fact) {
    if (!expr)
        return;

    if (auto binary = NodeCast<BinaryExpressionNode>(expr)) {
        if (binary->op == "+" || binary->op == "-" || binary->op == "*" || binary->op == "/" || binary->op == "//" || binary->op == "%" || binary->op == "^") {
            AddIdentifierUseFact(binary->left, argName, "number", fact);
            AddIdentifierUseFact(binary->right, argName, "number", fact);
        } else if (binary->op == "..") {
            AddIdentifierUseFact(binary->left, argName, "string", fact);
            AddIdentifierUseFact(binary->right, argName, "string", fact);
        } else if (binary->op == "<" || binary->op == ">" || binary->op == "<=" || binary->op == ">=" || binary->op == "==" || binary->op == "~=") {
            AddIdentifierUseFact(binary->left, argName, InferExpressionType(binary->right).value_or("unknown"), fact);
            AddIdentifierUseFact(binary->right, argName, InferExpressionType(binary->left).value_or("unknown"), fact);
        }
    } else if (auto unary = NodeCast<UnaryExpressionNode>(expr)) {
        if (unary->op == "not ")
            AddIdentifierUseFact(unary->operand, argName, "boolean", fact);
        else if (unary->op == "-" || unary->op == "#")
            AddIdentifierUseFact(unary->operand, argName, "number", fact);
    } else if (auto index = NodeCast<IndexExpressionNode>(expr)) {
        AddIdentifierUseFact(index->left, argName, "table", fact);
    } else if (auto member = NodeCast<MemberExpressionNode>(expr)) {
        AddIdentifierUseFact(member->table, argName, "table", fact);
    } else if (auto nameCall = NodeCast<NameCallExpressionNode>(expr)) {
        AddIdentifierUseFact(nameCall->calledOn, argName, "table", fact);
    } else if (auto call = NodeCast<CallExpressionNode>(expr); call && call->arguments.size() >= 2 && ParameterRenamer::IsCoroutineFinally(call->callee)) {
        AddIdentifierUseFact(call->arguments[0], argName, "thread", fact);
        AddIdentifierUseFact(call->arguments[1], argName, "(string, ...any) -> ()", fact);
    }
    ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { CollectBodyUseFactsFromExpression(child, argName, fact); });
}

static void CollectBodyUseFactsFromStatements(const std::vector<std::shared_ptr<Statement>> &stmts, const std::string &argName, TypeFact &fact) {
    for (const auto &stmt : stmts) {
        if (NodeCast<FunctionDeclarationNode>(stmt))
            continue;
        if (auto ifStmt = NodeCast<IfStatementNode>(stmt))
            AddIdentifierUseFact(ifStmt->condition, argName, "boolean", fact);
        else if (auto whileStmt = NodeCast<WhileStatementNode>(stmt))
            AddIdentifierUseFact(whileStmt->condition, argName, "boolean", fact);
        else if (auto repeatStmt = NodeCast<RepeatStatementNode>(stmt))
            AddIdentifierUseFact(repeatStmt->condition, argName, "boolean", fact);
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { CollectBodyUseFactsFromExpression(expr, argName, fact); });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) { CollectBodyUseFactsFromStatements(body, argName, fact); });
    }
}

static std::optional<std::string> InferArgumentTypeFromBody(FunctionDeclarationNode *fn, size_t argIndex) {
    if (!fn->argumentsNames.contains(static_cast<int32_t>(argIndex)) || !fn->lpFunctionBody)
        return std::nullopt;
    auto argName = GetSimpleIdentifierName(fn->argumentsNames.at(static_cast<int32_t>(argIndex))->argumentName);
    if (!argName)
        return std::nullopt;
    TypeFact fact;
    CollectBodyUseFactsFromStatements(fn->lpFunctionBody->body, *argName, fact);
    return fact.Resolve();
}

static void CollectCallFactsFromExpression(const std::shared_ptr<Expression> &expr, const FunctionMap &functions, InferenceFacts &facts);
static void CollectCallFactsFromStatements(const std::vector<std::shared_ptr<Statement>> &stmts, const FunctionMap &functions, InferenceFacts &facts);

static void CollectCallFactsFromExpression(const std::shared_ptr<Expression> &expr, const FunctionMap &functions, InferenceFacts &facts) {
    if (!expr)
        return;

    if (expr->nodeKind == ASTNodeKind::CallExpression) {
        const auto call = std::static_pointer_cast<CallExpressionNode>(expr);
        auto calleeName = GetSimpleIdentifierName(call->callee);
        const auto found = calleeName ? functions.find(*calleeName) : functions.end();
        if (found != functions.end() && found->second.size() == 1) {
            auto *fn = found->second.front().get();
            auto &fnFacts = facts[fn];
            if (fnFacts.size() < static_cast<size_t>(fn->argumentCount))
                fnFacts.resize(fn->argumentCount);
            for (size_t i = 0; i < call->arguments.size() && i < fnFacts.size(); ++i)
                fnFacts[i].Add(InferExpressionType(call->arguments[i]));
        }
        if (call->arguments.size() >= 2 && ParameterRenamer::IsCoroutineFinally(call->callee))
            if (const auto callback = NodeCast<FunctionDeclarationNode>(call->arguments[1]);
                callback && callback->argumentsNames.contains(0) && !callback->argumentsNames.at(0)->type)
                callback->argumentsNames.at(0)->type = MakeTypeAnnotation("string");
    }
    if (expr->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
        const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(expr);
        if (fn->lpFunctionBody)
            CollectCallFactsFromStatements(fn->lpFunctionBody->body, functions, facts);
        else
            ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { CollectCallFactsFromExpression(child, functions, facts); });
    } else
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { CollectCallFactsFromExpression(child, functions, facts); });
}

static void CollectCallFactsFromStatements(const std::vector<std::shared_ptr<Statement>> &stmts, const FunctionMap &functions, InferenceFacts &facts) {
    for (const auto &stmt : stmts) {
        if (stmt && stmt->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(stmt);
            CollectCallFactsFromExpression(fn, functions, facts);
            continue;
        }
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { CollectCallFactsFromExpression(expr, functions, facts); });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) { CollectCallFactsFromStatements(body, functions, facts); });
    }
}

static void AnnotateLocalDeclarations(std::vector<std::shared_ptr<Statement>> &stmts) {
    for (auto &stmt : stmts) {
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            auto type = decl->type ? std::nullopt : InferExpressionType(decl->value);
            if (type && *type != "nil" && *type != "table")
                decl->type = MakeTypeAnnotation(*type);
        } else if (auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->lpFunctionBody) {
            AnnotateLocalDeclarations(fn->lpFunctionBody->body);
        } else {
            ForEachChildBlock(stmt, AnnotateLocalDeclarations);
        }
    }
}

static std::optional<bool> EvaluateBooleanConstant(const std::shared_ptr<Expression> &expr) {
    if (auto boolean = AsLiteral<BooleanLiteralNode>(expr))
        return boolean->value;
    if (auto nil = AsLiteral<NilLiteralNode>(expr)) {
        (void)nil;
        return false;
    }
    if (auto unary = NodeCast<UnaryExpressionNode>(expr); unary && unary->op == "not ") {
        auto value = EvaluateBooleanConstant(unary->operand);
        if (value)
            return !*value;
    }
    if (auto binary = NodeCast<BinaryExpressionNode>(expr)) {
        const auto compare = [&](const auto left, const auto right) -> std::optional<bool> {
            if (binary->op == "==")
                return left == right;
            if (binary->op == "~=")
                return left != right;
            if (binary->op == "<")
                return left < right;
            if (binary->op == ">")
                return left > right;
            if (binary->op == "<=")
                return left <= right;
            if (binary->op == ">=")
                return left >= right;
            return std::nullopt;
        };
        if (const auto left = AsLiteral<NumberLiteralNode>(binary->left))
            if (const auto right = AsLiteral<NumberLiteralNode>(binary->right))
                return compare(left->value, right->value);
        if (const auto left = AsLiteral<IntegerLiteralNode>(binary->left))
            if (const auto right = AsLiteral<IntegerLiteralNode>(binary->right))
                return compare(left->value, right->value);
    }
    return std::nullopt;
}

static void OptimizeStatements(std::vector<std::shared_ptr<Statement>> &stmts) {
    for (size_t i = 0; i < stmts.size();) {
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmts[i]); fn && fn->lpFunctionBody)
            OptimizeStatements(fn->lpFunctionBody->body);
        ForEachChildBlock(stmts[i], OptimizeStatements);
        if (auto ifStmt = NodeCast<IfStatementNode>(stmts[i])) {
            auto cond = EvaluateBooleanConstant(ifStmt->condition);
            if (cond) {
                std::vector<std::shared_ptr<Statement>> replacement;
                if (*cond && ifStmt->thenBranch)
                    replacement = ifStmt->thenBranch->body;
                else if (!*cond && ifStmt->elseBranch)
                    replacement = ifStmt->elseBranch->body;
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
                if (!replacement.empty() && (NodeCast<ReturnStatementNode>(replacement.back()) ||
                                             NodeCast<BreakStatementNode>(replacement.back()) ||
                                             NodeCast<ContinueStatementNode>(replacement.back())))
                    stmts.resize(i);
                stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i), replacement.begin(), replacement.end());
                i += replacement.size();
                continue;
            }
        } else if (auto whileStmt = NodeCast<WhileStatementNode>(stmts[i])) {
            auto cond = EvaluateBooleanConstant(whileStmt->condition);
            if (cond && !*cond) {
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
                continue;
            }
        }
        ++i;
    }
}

static void ApplyFunctionArgumentFacts(const FunctionMap &functions, const InferenceFacts &facts) {
    for (const auto &[_, overloads] : functions) {
        for (const auto &fnPtr : overloads) {
            auto *fn = fnPtr.get();
            for (int32_t i = 0; i < fn->argumentCount; ++i) {
                if (!fn->argumentsNames.contains(i) || fn->argumentsNames.at(i)->type)
                    continue;
                std::optional<std::string> type;
                if (facts.contains(fn) && facts.at(fn).size() > static_cast<size_t>(i))
                    type = facts.at(fn)[i].Resolve();
                if (!type)
                    type = InferArgumentTypeFromBody(fn, i);
                if (!type)
                    type = "unknown";
                if (*type != "table" && *type != "nil")
                    fn->argumentsNames.at(i)->type = MakeTypeAnnotation(*type);
            }
        }
    }
}

static void InferTypes(ASTFunction &ast) {
    FunctionMap functions;
    CollectFunctionsFromStatements(ast.statements, functions);

    InferenceFacts facts;
    CollectCallFactsFromStatements(ast.statements, functions, facts);
    ApplyFunctionArgumentFacts(functions, facts);
    AnnotateLocalDeclarations(ast.statements);
}

static void OptimizeAST(ASTFunction &ast) { OptimizeStatements(ast.statements); }

DecompilationResult
Decompiler::CommonDecompilerEntry(const std::string &bytecode, Fission::InstructionDecoder *decoder, DecompilerFlags flags, uint32_t targetBytecodeId) {
    // outlives the stage release below, which frees most of what the decompile allocated
    Fission::NodeArenaScope arena;
    Fission::ScopedThrowingAssertHandler assertGuard;
    Fission::ScopedDecompileBudget budget(m_decompileBudget);
    const bool debugEnabled = (flags & DecompilerFlags::FissionDebugNotes) == DecompilerFlags::FissionDebugNotes;
    m_debugNotes.Reset(debugEnabled);
    controlFlowAnalyzer.SetDebugNotes(debugEnabled ? &m_debugNotes : nullptr);
    controlFlowAnalyzer.ForgetDispatchStates();
    ssaBuilder.SetDebugNotes(debugEnabled ? &m_debugNotes : nullptr);
    astLifter.SetDebugNotes(debugEnabled ? &m_debugNotes : nullptr);
    m_debugNotes.Add(FissionDebugStage::Pipeline, "decompilation started for {} bytecode bytes", bytecode.size());

    struct StageStateRelease {
        ASTLifter &lifter;
        SourceGenerator &generator;
        ~StageStateRelease() {
            lifter.ReleaseRetainedState();
            generator.ReleaseRetainedState();
        }
    } releaseStageState{astLifter, sourceGenerator};

    if (decoder == nullptr) {
        DecompilationResult failure{"", "", "", DecompileResult::FailedToDecompile};
        m_debugNotes.Add(FissionDebugStage::Pipeline, "stopped before deserialization because decoder is null");
        failure.debugNotes = m_debugNotes.Render();
        return failure;
    }

    try {
        auto result = CommonDecompilerEntryImpl(bytecode, decoder, flags, targetBytecodeId);
        result.debugNotes = m_debugNotes.Render();
        return result;
    } catch (const std::exception &error) {
        if (m_orphansAttached) {
            astLifter.ReleaseRetainedState();
            m_debugNotes.Reset(debugEnabled);
            m_hostOrphans = false;
            struct RestoreHosting {
                bool &flag;
                ~RestoreHosting() { flag = true; }
            } restoreHosting{m_hostOrphans};
            try {
                auto retried = CommonDecompilerEntryImpl(bytecode, decoder, flags, targetBytecodeId);
                retried.debugNotes = m_debugNotes.Render();
                return retried;
            } catch (const std::exception &) {
            }
        }
        // A legitimately deep closure chain is refused by the nesting guard; retry once with closure
        // body sharing, which collapses the DAG unfolding instead of refusing valid compiler output.
        if (std::strstr(error.what(), "closure nesting is too deep") != nullptr) {
            astLifter.ReleaseRetainedState();
            m_debugNotes.Reset(debugEnabled);
            SetForcedClosureLifting(true);
            struct ResetForced {
                ~ResetForced() { SetForcedClosureLifting(false); }
            } resetForced;
            try {
                auto retried = CommonDecompilerEntryImpl(bytecode, decoder, flags, targetBytecodeId);
                retried.debugNotes = m_debugNotes.Render();
                return retried;
            } catch (const std::exception &retryError) {
                m_debugNotes.Add(FissionDebugStage::Pipeline, "sharing retry aborted: {}", retryError.what());
            }
        }
        DecompilationResult failure{};
        // A DecompilerError is the safety boundary declining malformed/unsupported input. That is a
        // property of the input, not an internal failure, so hosts can distinguish a clean rejection
        // (HTTP 4xx) from a genuine decompiler fault (HTTP 5xx). Keep the message; the server needs
        // it to tell the client why the input was refused.
        const bool malformedInput = dynamic_cast<const Fission::DecompilerError *>(&error) != nullptr;
        failure.resultCode = malformedInput ? DecompileResult::FailedToDeserialize : DecompileResult::FailedToDecompile;
        failure.errorMessage = error.what();
        m_debugNotes.Add(FissionDebugStage::Pipeline, "aborted: {}", error.what());
        failure.debugNotes = m_debugNotes.Render();
#ifndef PRODUCTION_BUILD
        failure.decompilationOutput = std::string("--[[ Fission failed to decompile this chunk: ") + error.what() + " ]]";
#endif
        return failure;
    } catch (...) {
        DecompilationResult failure{"", "", "", DecompileResult::FailedToDecompile};
        m_debugNotes.Add(FissionDebugStage::Pipeline, "aborted with a non-standard exception");
        failure.debugNotes = m_debugNotes.Render();
        return failure;
    }
}

// Luau's parser caps nesting; source nested past that cap cannot be read back, so it is refused rather than returned
static void RequireParsableNesting(const std::string &source, size_t deepestIndentation) {
    constexpr size_t kParseCheckDepth = 100;
    if (deepestIndentation < kParseCheckDepth)
        return;
    Luau::Allocator allocator;
    Luau::AstNameTable names(allocator);
    const auto parsed = Luau::Parser::parse(source.data(), source.size(), names, allocator, Luau::ParseOptions{});
    for (const auto &error : parsed.errors)
        if (error.getMessage().find("recursion") != std::string::npos)
            throw Fission::DecompilerError(std::format("the decompiled source nests deeper than the Luau parser accepts: {}", error.getMessage()));
}

DecompilationResult
Decompiler::CommonDecompilerEntryImpl(const std::string &bytecode, Fission::InstructionDecoder *decoder, DecompilerFlags flags, uint32_t targetBytecodeId) {
    DEBUG_ASSERT(decoder != nullptr);
    DecompilationResult res{};
#ifndef PRODUCTION_BUILD
    if (!bytecode.empty() && bytecode.front() == '\0') {
        res.resultCode = DecompileResult::FailedToDeserialize;
        res.errorMessage = "Nothing to decompile, bytecode is a script error: " + bytecode.substr(1);
        m_debugNotes.Add(FissionDebugStage::Pipeline, "compiler input contains an error diagnostic instead of bytecode");
        return res;
    }
#endif
    const auto deserializeStart = std::chrono::steady_clock::now();
    auto deserializedBytecode = deserializer.Deserialize(bytecode);
    const auto deserializeEnd = std::chrono::steady_clock::now();
    if (!deserializedBytecode || deserializedBytecode->functions.empty()) {
        m_debugNotes.Add(FissionDebugStage::Pipeline, "deserializer produced no functions");
        return {"", "", "", DecompileResult::FailedToDeserialize};
    }
    m_debugNotes.Add(FissionDebugStage::Pipeline, "deserialized {} functions", deserializedBytecode->functions.size());

    if (targetBytecodeId != UINT32_MAX) {
        DeserializedFunction *target = nullptr;
        for (auto &function : deserializedBytecode->functions) {
            if (function.bytecodeId == targetBytecodeId) {
                target = &function;
                break;
            }
        }
        if (!target) {
            m_debugNotes.Add(FissionDebugStage::Pipeline, "requested function {} was not present", targetBytecodeId);
            return {"", "", "", DecompileResult::FailedToDeserialize};
        }
        deserializedBytecode->lpMainFunction = target;
    }
    m_orphansAttached = false;
    if (m_hostOrphans && targetBytecodeId == UINT32_MAX && deserializedBytecode->lpMainFunction) {
        // a child list naming itself is malformed: leave the module as it came (unrolled loops list a child more than once)
        boost::unordered_flat_set<const DeserializedFunction *> listed;
        bool wellFormed = true;
        for (const auto &function : deserializedBytecode->functions)
            for (const auto *child : function.subfunctions) {
                wellFormed = wellFormed && child != &function;
                listed.insert(child);
            }
        for (const auto &function : deserializedBytecode->functions)
            for (const auto &constant : function.constants)
                if (const auto *proto = std::get_if<LuauProto>(&constant.constantData))
                    listed.insert(*proto);
        for (auto &function : deserializedBytecode->functions)
            if (wellFormed && &function != deserializedBytecode->lpMainFunction && !listed.contains(&function)) {
                function.bOrphan = true;
                deserializedBytecode->lpMainFunction->subfunctions.push_back(&function);
                m_orphansAttached = true;
            }
    }

    auto bytecodeLifter = BytecodeLifter{decoder};
    const auto bytecodeLiftStart = std::chrono::steady_clock::now();
    auto liftedBytecode = bytecodeLifter.LiftDeserializedBytecode(*deserializedBytecode);
    const auto bytecodeLiftEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(
        FissionDebugStage::Pipeline, "bytecode lift produced {} root instructions and {} nested functions", liftedBytecode.instructions.size(),
        liftedBytecode.subfunctions.size()
    );
    const auto inlineSources = BuildInlineSourceMap(*deserializedBytecode, decoder, liftedBytecode);
    AssignInlineOrigins(liftedBytecode, *inlineSources);

    const auto controlFlowAnalyzeStart = std::chrono::steady_clock::now();
    const auto basicBlockIdentificationStart = std::chrono::steady_clock::now();
    auto controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
    const auto basicBlockIdentificationEnd = std::chrono::steady_clock::now();

    const auto optimizeGraphStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
    const auto optimizeGraphEnd = std::chrono::steady_clock::now();

    // Dead code after an infinite loop must not contribute back-edges or exits to live loops.
    const auto unreachablePruningStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
    const auto unreachablePruningEnd = std::chrono::steady_clock::now();

    const auto identifyLoopStructuresStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
    const auto identifyLoopStructuresEnd = std::chrono::steady_clock::now();
    const auto controlFlowAnalyzeEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(FissionDebugStage::Pipeline, "CFA retained {} root blocks", controlFlowAnalyzedFunction.basicBlocks.size());

    const auto ssaStart = std::chrono::steady_clock::now();
    ssaBuilder.Build(controlFlowAnalyzedFunction);
    const auto ssaEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(FissionDebugStage::Pipeline, "SSA recorded {} root definitions", controlFlowAnalyzedFunction.definitionMap.size());

    const auto irOptimizationStart = std::chrono::steady_clock::now();
    // Recover inlined call sites before any folding: the recovery matches the expanded body against the
    // line table, which constant propagation is free to rewrite.
    // A call recovered inside another inlined body joins that body's region, which the next round recovers.
    for (int round = 0; round < 4 && (flags & DecompilerFlags::RecoverInline) == DecompilerFlags::RecoverInline &&
                        RecoverInlinedCalls(controlFlowAnalyzedFunction, *inlineSources);
         ++round) {
        controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
        controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
        controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
        controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
        ssaBuilder.Build(controlFlowAnalyzedFunction);
    }
    // Fold, clean, and re-run the whole control-flow analysis until the graph stops changing. The
    // bounded loop converges instead of trusting a single pass: each constant propagation rewrites
    // instructions and repartitions the graph, which can expose another foldable branch or an empty
    // forwarder. Hosts opt in with OptimizeIR.
    if ((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR) {
        for (int round = 0; round < 16; ++round) {
            if (!Fission::ConstantPropagation{}.Run(controlFlowAnalyzedFunction).Changed())
                break;
            controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
            controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
            controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
            controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
            ssaBuilder.Build(controlFlowAnalyzedFunction);
        }
    }
    const auto irOptimizationEnd = std::chrono::steady_clock::now();

    const auto astStart = std::chrono::steady_clock::now();
    astLifter.SetInlineSources(inlineSources);
    astLifter.SetKeepUnreadLocals(!controlFlowAnalyzer.Flattened() && (flags & DecompilerFlags::OptimizeIR) != DecompilerFlags::OptimizeIR);
    auto liftedAST = astLifter.Lift(controlFlowAnalyzedFunction);
    if (auto impls = TakeHoistedClosureImpls(); !impls.empty())
        liftedAST.statements.insert(liftedAST.statements.begin(), impls.begin(), impls.end());
    AddDecompilerOptionsToHeader(liftedAST, flags);
    const size_t statementsBeforeRewrite = liftedAST.statements.size();
    const bool vanillaEnvironment = (flags & DecompilerFlags::VanillaEnvironment) == DecompilerFlags::VanillaEnvironment;
    const bool robloxProgram = !vanillaEnvironment || ProgramUsesRobloxGlobals(liftedBytecode);
    // the rewriters read only the AST, so the IR and SSA go now unless an output below renders them
    const auto wants = [&](DecompilerFlags flag) { return (flags & flag) == flag; };
    if (wants(DecompilerFlags::OmitIR) && !wants(DecompilerFlags::PrintIR) && !wants(DecompilerFlags::WriteIRToFile) &&
        !wants(DecompilerFlags::GenerateIRGraph) && !wants(DecompilerFlags::GenerateSSAIRGraph) && !wants(DecompilerFlags::CaptureCFGGraph)) {
        controlFlowAnalyzedFunction = {};
        liftedBytecode = {};
    }

    const auto astRewriteStart = std::chrono::steady_clock::now();
    struct RewriteStage {
        std::string_view name;
        std::chrono::duration<float> time{};
        int passes = 0;
    };
    std::vector<RewriteStage> rewriteStages;
    std::string_view rewriteStage = "Structure";
    // passes are reported per stage; `name` labels the pass at its call site
    const auto timeRewriter = [&](const char *name, auto &&run) {
        (void)name;
        const auto start = std::chrono::steady_clock::now();
#ifdef FISSION_VERIFY_MENTION_CACHE
        g_verifyPass = name;
#endif
        run();
        if (rewriteStages.empty() || rewriteStages.back().name != rewriteStage)
            rewriteStages.push_back({rewriteStage});
        rewriteStages.back().time += std::chrono::steady_clock::now() - start;
        ++rewriteStages.back().passes;
    };
    timeRewriter("Inline Region Marker", [&] { InlineRegionMarker{inlineSources}.Run(liftedAST.statements); });
    timeRewriter("Short-Circuit Chain Folder", [&] { ShortCircuitChainFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    // Hoisting must run while names still identify registers and before later passes reshape scopes.
    timeRewriter("Pcall Result Renamer", [&] { PcallResultRenamer{}.Run(liftedAST.statements); });
    timeRewriter("Declaration Hoister 1", [&] { DeclarationHoister{}.Run(liftedAST.statements); });
    // Fuse single-use generated temporaries before the short-circuit passes look for value diamonds.
    timeRewriter("Local Fusion", [&] { LocalFusion{}.Run(liftedAST.statements); });

    timeRewriter("Short-Circuit Folder", [&] { ShortCircuitFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    // Conditions feed the loop and branch shape decisions below, so normalize them first.
    timeRewriter("Condition Folder", [&] { ConditionFolder{}.Run(liftedAST.statements); });
    timeRewriter("While-True Repeat Rewriter", [&] { WhileTrueRepeatRewriter{}.Run(liftedAST.statements); });
    // Method reconstruction must precede dead-local elimination.
    timeRewriter("Class Method Rewriter", [&] { ClassMethodRewriter{}.Run(liftedAST.statements); });
    timeRewriter("Declaration Hoister 2", [&] { DeclarationHoister{}.Run(liftedAST.statements); });
    // Hoister 2 promotes a reused register's first assignment back into a declaration; fuse that
    // binding into its immediate consumer so register recycling does not leave `v = expr` steps.
    timeRewriter("Local Fusion 2", [&] { LocalFusion{}.Run(liftedAST.statements); });
    timeRewriter("Dead Local Eliminator 1", [&] { DeadLocalEliminator{}.Run(liftedAST.statements); });
    timeRewriter("Self-Assignment Eliminator", [&] { SelfAssignmentEliminator{}.Run(liftedAST.statements); });
    timeRewriter("If-Chain Simplifier", [&] { IfChainSimplifier{}.Run(liftedAST.statements); });
    // The if-chain pass flattens `if c then break else rest end` into a leading guard, so loop guards
    // are only foldable once it has run. The earlier run normalizes conditions for its branch decisions.
    timeRewriter("Condition Folder 2", [&] { ConditionFolder{}.Run(liftedAST.statements); });
    // Roblox-only naming: plain Luau has no `game:GetService`/`FindFirstChild`/attributes/properties
    // contract, and a `require` result has no path-derived script name there. A host that runs vanilla
    // programs asks for that with VanillaEnvironment; otherwise these renamers still apply (a vanilla
    // encoder can carry a Roblox program, and embedded hosts may rely on the names). A Roblox program
    // in plain bytecode still has Roblox globals, so it keeps the source-derived names.
    rewriteStage = "Naming";
    timeRewriter("Loop Variable Renamer", [&] { LoopVariableRenamer{}.Run(liftedAST.statements); });
    timeRewriter("Name Inference", [&] {
        std::vector<ScopeAwareRenamer::Pass> passes;
        if (robloxProgram) {
            passes.push_back({ChildLookupRenamer::Detect});
            passes.push_back({RequireRenamer::Detect});
            passes.push_back({GetterRenamer::Detect});
            passes.push_back({AttributeRenamer::Detect, true});
            passes.push_back({PropertyRenamer::Detect});
            passes.push_back({NameFieldRenamer::Detect});
        } else if (!ProgramUsesEnvironmentSensitiveCalls(*deserializedBytecode)) {
            // Plain-Luau module imports (`import("modules/Foo")`) and field reads are ordinary table
            // access, not the Roblox require/child-lookup contract.
            passes.push_back({RequireRenamer::Detect});
            passes.push_back({GetterRenamer::Detect});
            passes.push_back({PropertyRenamer::Detect});
            passes.push_back({NameFieldRenamer::Detect});
        }
        passes.push_back({ConstructorResultRenamer::Detect});
        passes.push_back({LengthCountRenamer::Detect});
        // Assignment-based naming is weakest and runs after source-based naming; a field or global still names a
        // local better than its value's kind.
        passes.push_back({ReverseFieldRenamer::Detect});
        passes.push_back({GlobalAssignmentRenamer::Detect});
        ScopeAwareRenamer::Run(liftedAST.statements, passes);
    });
    if (vanillaEnvironment && (flags & DecompilerFlags::AutoNameVariables) == DecompilerFlags::AutoNameVariables)
        timeRewriter("Kind Renamer", [&] { KindRenamer{}.Run(liftedAST.statements); });
    // Fold branch assignments before scope blocks separate declarations from their diamonds.
    rewriteStage = "Value Folding";
    timeRewriter("If-Expression Folder", [&] { IfExpressionFolder{}.Run(liftedAST.statements); });
    // Value diamonds only become plain assignments after the if-expression fold, so the and-chain
    // terminal shape is complete here; dead-local elimination below then drops the emptied bindings.
    timeRewriter("Guarded Value Folder", [&] { GuardedValueFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    timeRewriter("And-Chain Folder", [&] { AndChainFolder{}.Run(liftedAST.statements); });
    timeRewriter("If-Expression Folder 2", [&] { IfExpressionFolder{}.Run(liftedAST.statements); });
    timeRewriter("Write-Only Local Eliminator", [&] { WriteOnlyLocalEliminator{}.Run(liftedAST.statements); });
    timeRewriter("Bool Store Folder", [&] { BoolStoreFolder{}.Run(liftedAST.statements); });
    // the compiler keeps only arms it could not decide, so outside flattened code they are the source's own
    const bool decideArms = controlFlowAnalyzer.Flattened() || (flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR;
    timeRewriter("Dead Arm Pruner", [&] { DeadArmPruner{decideArms, decideArms}.Run(liftedAST.statements); });
    timeRewriter("Write-Only Local Eliminator 2", [&] { WriteOnlyLocalEliminator{}.Run(liftedAST.statements); });
    timeRewriter("Dead Local Eliminator 2", [&] { DeadLocalEliminator{}.Run(liftedAST.statements); });

    // Export folding reads the module's statements in their unwrapped shape, so it has to run before
    // scope blocks split them apart.
    if (deserializedBytecode->lpMainFunction->flags & LPF_USES_EXPORT)
        ExportDeclarationRewriter::Run(liftedAST.statements);
    // Scope blocks run last against final statement lifetimes.
    rewriteStage = "Scoping";
    timeRewriter("Scope Block Introducer", [&] { ScopeBlockIntroducer{}.Run(liftedAST.statements); });
    timeRewriter("Declaration Hoister 3", [&] { DeclarationHoister{}.Run(liftedAST.statements); });
    // Hoister 3 promotes loop/branch writes into declarations; fuse those bindings into the
    // expression that consumes them before the block structure is finalized.
    timeRewriter("Local Fusion 3", [&] { LocalFusion{}.Run(liftedAST.statements); });
    timeRewriter("Scope Block Flattener", [&] {
        ScopeBlockFlattener{}.Run(
            liftedAST.statements, (flags & DecompilerFlags::OmitFissionComments) == static_cast<DecompilerFlags>(0) || !vanillaEnvironment
        );
    });
    timeRewriter("If-Expression To Logical", [&] { IfExpressionToLogical{}.Run(liftedAST.statements, vanillaEnvironment && inlineSources->constantOperands); });
    timeRewriter("Leading Declaration Sink", [&] { LeadingDeclarationSink{}.Run(liftedAST.statements); });
    // Rebuild constructors the lifter split into an empty table plus field stores; consecutive
    // stores into a fresh table preserve evaluation order and enable the compiler's table template.
    timeRewriter("Table Constructor Rebuilder", [&] { TableConstructorRebuilder{}.Run(liftedAST.statements); });
    // Sinking materializes declarations at their first use; a single-use one is still an inline
    // expression and fusing it removes a temporary the reference source never had. Several passes
    // are needed because one fuse makes the next declaration adjacent to its reader.
    for (int pass = 0; pass < 2; ++pass)
        timeRewriter("Local Fusion 4", [&] { LocalFusion{}.Run(liftedAST.statements); });
    if (vanillaEnvironment) {
        // After declaration sinking, a remaining value-shaped if in assignment position is a real
        // assignment (not a declaration to merge). Convert it to a balanced if so the depth metric
        // sees the true block shape; simple local targets recompile identically.
        timeRewriter("If-Expression To Statement", [&] { IfExpressionToStatement{}.Run(liftedAST.statements); });
    }
    // A bare prologue local whose uses are dominated by one write in disjoint branches becomes a
    // per-branch declaration, removing the entry LOADNIL without sharing a value across branches.
    timeRewriter("Local Declaration Splitter", [&] { LocalDeclarationSplitter{}.Run(liftedAST.statements); });
    // Scoped mention resolution can leave a bare declaration above the write that initializes it;
    // sink those so the binding sits at its first use instead of shifting register first-use order.
    timeRewriter("Leading Declaration Sink (late)", [&] { LeadingDeclarationSink{}.Run(liftedAST.statements); });
    timeRewriter("Loop Variable Write Folder", [&] { LoopVariableWriteFolder{}.Run(liftedAST.statements); });
    timeRewriter("Deep Chain Splitter", [&] { DeepChainSplitter{}.Run(liftedAST.statements); });
    timeRewriter("Long If-Chain Splitter", [&] { LongIfChainSplitter{}.Run(liftedAST.statements); });
    const auto astRewriteEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(
        FissionDebugStage::Pipeline, "AST rewrites changed root statement count from {} to {}", statementsBeforeRewrite, liftedAST.statements.size()
    );

    if ((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR)
        OptimizeAST(liftedAST);

    const auto typeInferenceStart = std::chrono::steady_clock::now();
    // bytecode type info is the source's own annotations: an untyped slot there was untyped in the source
    if ((flags & DecompilerFlags::InferTypes) == DecompilerFlags::InferTypes &&
        std::ranges::none_of(deserializedBytecode->functions, [](const DeserializedFunction &function) { return !function.typeinfo.empty(); }))
        InferTypes(liftedAST);
    const auto typeInferenceEnd = std::chrono::steady_clock::now();

    const auto robloxPropagationStart = std::chrono::steady_clock::now();
    const auto inferRobloxTypes = (flags & DecompilerFlags::InferRobloxTypes) == DecompilerFlags::InferRobloxTypes;
    const auto autoNameVariables = (flags & DecompilerFlags::AutoNameVariables) == DecompilerFlags::AutoNameVariables;
    // Roblox type names and call-derived local names (RunService, Humanoid, ...) do not exist in a
    // plain-Luau host; the server signals that with VanillaEnvironment, except for programs that
    // actually use Roblox globals.
    if (robloxProgram && (inferRobloxTypes || autoNameVariables))
        RobloxTypeInferer{}.Infer(liftedAST, inferRobloxTypes, autoNameVariables);
    // Type annotations are attached above, so parameter types are readable here.
    rewriteStage = "Final Naming";
    timeRewriter("Parameter Renamer", [&] { ParameterRenamer{}.Run(liftedAST.statements, vanillaEnvironment); });
    // Parameter/local renames above can introduce a shadow of an enclosing binding; fix those last so
    // the emitted names are safe against hostile or heuristic collisions.
    timeRewriter("Shadow Renamer", [&] { ShadowRenamer{}.Run(liftedAST.statements); });
    // Parameter/type naming can materialize a bare declaration that did not exist at the earlier
    // split stage; split those too, then repair any shadow the new per-branch locals introduced.
    timeRewriter("Local Declaration Splitter (late)", [&] { LocalDeclarationSplitter{}.Run(liftedAST.statements); });
    timeRewriter("Shadow Renamer (late)", [&] { ShadowRenamer{}.Run(liftedAST.statements); });
    ScopeAwareRenamer::PruneStaleRenameComments(liftedAST.statements);
    ConstLocalMarker{}.Run(liftedAST.statements);
    timeRewriter("Multiple Assignment Folder", [&] { MultipleAssignmentFolder{}.Run(liftedAST.statements); });
    // ConstantConditionFolder{}.Run(liftedAST.statements);
    const auto robloxPropagationEnd = std::chrono::steady_clock::now();

    // an unread local left in place for its possible metamethod gets a note saying why
    if ((flags & DecompilerFlags::OmitFissionComments) == static_cast<DecompilerFlags>(0))
        DeadLocalEliminator{true}.Run(liftedAST.statements);

    RootNode root{liftedAST.statements};

    sourceGenerator.bOmitInformationalComments = (flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments;
    sourceGenerator.vectorConstructor = dynamic_cast<Fission::RobloxClientDecoder *>(decoder) ? "Vector3.new" : "vector.create";
    sourceGenerator.m_bUseMathHugeForInfinity = !StatementsDeclareName(liftedAST.statements, "math");
    const auto sgenStart = std::chrono::steady_clock::now();
    auto generator = sourceGenerator.GenerateSource(&root);
    if (sourceGenerator.SawVectorConstant()) {
        const std::string_view constructorRoot = std::string_view(sourceGenerator.vectorConstructor).substr(0, sourceGenerator.vectorConstructor.find('.'));
        // The alias protects against user code rebinding the constructor table. Under --no-comments the
        // benchmark host asked for a minimal chunk; when the table is untouched, use it directly so the
        // output recompiles to the same vector-constant loads as the reference.
        const bool constructorIsBound =
            StatementsDeclareName(liftedAST.statements, constructorRoot) || StatementsAssignName(liftedAST.statements, constructorRoot);
        const bool minimalChunk = (flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments;
        if (constructorIsBound || !minimalChunk) {
            std::string alias = "__fissionVectorCtor";
            while (generator.find(alias) != std::string::npos)
                alias += '_';
            generator = sourceGenerator.GenerateSource(&root, std::move(alias));
        }
    }
    const auto sgenEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(FissionDebugStage::Pipeline, "source generation emitted {} bytes", generator.size());

    const auto printIR = (flags & DecompilerFlags::PrintIR) == DecompilerFlags::PrintIR;
    if (printIR) // debug echo only; unconditional writes to std::cout race across threads and spam embedders
        std::cout << "generated source code:\n" << generator << '\n';

    const auto writeIR = (flags & DecompilerFlags::WriteIRToFile) == DecompilerFlags::WriteIRToFile;
    const auto omitIR = (flags & DecompilerFlags::OmitIR) == DecompilerFlags::OmitIR;
    auto formattedIR = !omitIR || printIR || writeIR ? FormatAnalyzedIR(controlFlowAnalyzedFunction) : std::string{};
    if (printIR || writeIR) {
        if (writeIR)
            writefile(std::filesystem::path{"ir_out.txt"}, formattedIR);
    }

    const auto generateIRGraph = (flags & DecompilerFlags::GenerateIRGraph) == DecompilerFlags::GenerateIRGraph;
    const auto generateSSAGraph = (flags & DecompilerFlags::GenerateSSAIRGraph) == DecompilerFlags::GenerateSSAIRGraph;
    if (generateIRGraph || generateSSAGraph) {
        const auto dotGraph = visualizer.GenerateDotGraph(
            controlFlowAnalyzedFunction, generateIRGraph && generateSSAGraph ? GraphContent::Both
                                         : generateIRGraph == true           ? GraphContent::IROnly
                                                                             : GraphContent::SSAOnly
        );

        writefile("cfg.dot", dotGraph);
    }

    // Capture requested server artifacts without file I/O.
    if ((flags & DecompilerFlags::CaptureCFGGraph) == DecompilerFlags::CaptureCFGGraph) {
        const bool includeSSA = (flags & DecompilerFlags::FissionDebugNotes) == DecompilerFlags::FissionDebugNotes;
        res.cfgGraph = GraphVisualizer::GenerateDotGraph(controlFlowAnalyzedFunction, includeSSA ? GraphContent::SSAOnly : GraphContent::IROnly);
    }

    if ((flags & DecompilerFlags::CaptureAST) == DecompilerFlags::CaptureAST) {
        AstJsonSerializer astSerializer{};
        res.astJson = astSerializer.Serialize(&root);
    }

    if ((flags & DecompilerFlags::PrintTimingBreakdown) == DecompilerFlags::PrintTimingBreakdown) {
        std::string rewriterTimings;
        for (const auto &stage : rewriteStages)
            rewriterTimings += std::format("\t\t{}: {} ({} passes)\n", stage.name, stage.time, stage.passes);
        res.timingStatistics = std::format(
            "Decompilation Breakdown:\n\t"
            "Deserializing Bytecode: {}\n\t"
            "Lifting into IR: {}\n\t"
            "Control Flow Analysis: {}\n\t"
            "\tDetermining Basic Blocks: {}\n\t"
            "\tGraph Optimization: {}\n\t"
            "\tBlock Pruning: {}\n\t"
            "\tStructure Identification: {}\n\t"
            "IR -> SSA Form: {}\n\t"
            "IR (SSA) -> AST: {}\n\t"
            "AST Rewriting: {}\n{}\t"
            "AST -> Source Code: {}\n\t"
            "IR Optimization: {}\n\t"
            "Type Propagation: {}\n\t"
            "Roblox TypeName/Name Propagation: {}",
            std::chrono::duration<float>(deserializeEnd - deserializeStart), std::chrono::duration<float>(bytecodeLiftEnd - bytecodeLiftStart),
            std::chrono::duration<float>(controlFlowAnalyzeEnd - controlFlowAnalyzeStart),
            std::chrono::duration<float>(basicBlockIdentificationEnd - basicBlockIdentificationStart),
            std::chrono::duration<float>(optimizeGraphEnd - optimizeGraphStart), std::chrono::duration<float>(unreachablePruningEnd - unreachablePruningStart),
            std::chrono::duration<float>(identifyLoopStructuresEnd - identifyLoopStructuresStart), std::chrono::duration<float>(ssaEnd - ssaStart),
            std::chrono::duration<float>(astRewriteStart - astStart), std::chrono::duration<float>(astRewriteEnd - astRewriteStart), rewriterTimings,
            std::chrono::duration<float>(sgenEnd - sgenStart), std::chrono::duration<float>(irOptimizationEnd - irOptimizationStart),
            std::chrono::duration<float>(typeInferenceEnd - typeInferenceStart), std::chrono::duration<float>(robloxPropagationEnd - robloxPropagationStart)
        );
    }

    res.irOutput = std::move(formattedIR);
    RequireParsableNesting(generator, sourceGenerator.dwDeepestIndentation);
    // a hot comment only counts ahead of the first token
    if (deserializedBytecode->lpMainFunction->flags & LPF_NATIVE_MODULE)
        generator.insert(0, "--!native\n");
    res.resultCode = DecompileResult::Success;
    res.decompilationOutput = std::move(generator);
    return res;
}

namespace {
    // Luau's parser recurses once per nesting level with large (especially debug) frames, so a few
    // hundred nested constructors overflow the calling thread before Luau's own recursion limit can
    // fire. Compile on a dedicated thread with room to spare; the decompile below keeps running on
    // the caller's stack, so a decompiler-side overflow still surfaces instead of hiding behind this
    // bigger one.
    constexpr size_t kLuauCompileStackSize = 8u * 1024u * 1024u;

    struct CompileArgs {
        const std::string *source;
        const Luau::CompileOptions *options;
        std::promise<std::string> *done;
    };

    void RunLuauCompile(CompileArgs *args) {
        try {
            args->done->set_value(Luau::compile(*args->source, *args->options));
        } catch (...) {
            args->done->set_exception(std::current_exception());
        }
    }

#ifdef _WIN32
    unsigned __stdcall CompileThreadMain(void *param) {
        RunLuauCompile(static_cast<CompileArgs *>(param));
        return 0;
    }
#else
    void *CompileThreadMain(void *param) {
        RunLuauCompile(static_cast<CompileArgs *>(param));
        return nullptr;
    }
#endif

    std::string CompileOnLargeStack(const std::string &source, const Luau::CompileOptions &options) {
        std::promise<std::string> done;
        CompileArgs args{&source, &options, &done};
        std::future<std::string> result = done.get_future();
#ifdef _WIN32
        // _beginthreadex (not CreateThread) so the CRT the parser allocates with is per-thread ready.
        const uintptr_t thread = _beginthreadex(nullptr, static_cast<unsigned>(kLuauCompileStackSize), &CompileThreadMain, &args, 0, nullptr);
        if (thread == 0)
            return Luau::compile(source, options); // same as before when no thread is available
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-reinterpret-cast): Win32 thread APIs traffic in HANDLE.
        auto handle = reinterpret_cast<HANDLE>(thread);
        WaitForSingleObject(handle, INFINITE);
        CloseHandle(handle);
#else
        pthread_attr_t attr{};
        pthread_t thread{};
        bool created = pthread_attr_init(&attr) == 0;
        if (created) {
            created = pthread_attr_setstacksize(&attr, kLuauCompileStackSize) == 0 && pthread_create(&thread, &attr, &CompileThreadMain, &args) == 0;
            pthread_attr_destroy(&attr);
        }
        if (!created)
            return Luau::compile(source, options); // same as before when no thread is available
        pthread_join(thread, nullptr);
#endif
        return result.get(); // rethrows a compile failure on the caller thread
    }
    // Deeply nested ASTs recurse through every rewriter, one frame per nesting level. A branch-heavy
    // program (hundreds of nested `if`s, long `and` chains) overflows the caller's 1 MB stack, so the
    // pipeline runs on a dedicated thread with room to spare; the time budget arms itself there.
    constexpr size_t kDecompileStackSize = 32u * 1024u * 1024u;

    struct DecompileTask {
        std::function<void()> run;
    };

#ifdef _WIN32
    unsigned __stdcall DecompileThreadMain(void *param) {
        static_cast<DecompileTask *>(param)->run();
        return 0;
    }
#else
    void *DecompileThreadMain(void *param) {
        static_cast<DecompileTask *>(param)->run();
        return nullptr;
    }
#endif

    void RunOnLargeStack(size_t stackSize, const std::function<void()> &run) {
        DecompileTask task{run};
#ifdef _WIN32
        const uintptr_t thread = _beginthreadex(nullptr, static_cast<unsigned>(stackSize), &DecompileThreadMain, &task, 0, nullptr);
        if (thread == 0) {
            run(); // same as before when no thread is available
            return;
        }
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-reinterpret-cast): Win32 thread APIs traffic in HANDLE.
        auto handle = reinterpret_cast<HANDLE>(thread);
        WaitForSingleObject(handle, INFINITE);
        CloseHandle(handle);
#else
        pthread_attr_t attr{};
        pthread_t thread{};
        bool created = pthread_attr_init(&attr) == 0;
        if (created) {
            created = pthread_attr_setstacksize(&attr, stackSize) == 0 && pthread_create(&thread, &attr, &DecompileThreadMain, &task) == 0;
            pthread_attr_destroy(&attr);
        }
        if (!created) {
            run(); // same as before when no thread is available
            return;
        }
        pthread_join(thread, nullptr);
#endif
    }
} // namespace

DecompilationResult Decompiler::CommonDecompilerEntryOnLargeStack(
    const std::string &bytecode, Fission::InstructionDecoder *decoder, DecompilerFlags flags, uint32_t targetBytecodeId
) {
    DecompilationResult result{};
    std::exception_ptr failure;
    RunOnLargeStack(kDecompileStackSize, [&] {
        try {
            result = CommonDecompilerEntry(bytecode, decoder, flags, targetBytecodeId);
        } catch (...) {
            failure = std::current_exception();
        }
    });
    if (failure)
        std::rethrow_exception(failure);
    return result;
}

DecompilationResult Decompiler::DecompileTestCode(const std::string &testCode, const DecompilerFlags flags, const Luau::CompileOptions &compileOpts) {
    try {
        const auto compiledBytecode = CompileOnLargeStack(testCode, compileOpts);
        auto normalDecoder = Fission::InstructionDecoder{};
        return CommonDecompilerEntryOnLargeStack(compiledBytecode, &normalDecoder, flags);
    } catch (...) {
        return {"", "", "", DecompileResult::FailedToDecompile};
    }
}

DecompilationResult Decompiler::DecompileTestCodeFromFile(const std::string &fileName, const DecompilerFlags flags, const Luau::CompileOptions &compileOpts) {
    const auto readFile = readfile(std::filesystem::path(fileName));
    if (!readFile)
        return {"", "", "", DecompileResult::FailedToReadFile};

    return DecompileTestCode(*readFile, flags, compileOpts);
}

DecompilationResult Decompiler::DecompileVanillaBytecode(const std::string &bytecode, DecompilerFlags flags) {
    auto normalDecoder = Fission::InstructionDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &normalDecoder, flags);
}

DecompilationResult Decompiler::DecompileVanillaFunction(const std::string &bytecode, uint32_t bytecodeId, DecompilerFlags flags) {
    auto normalDecoder = Fission::InstructionDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &normalDecoder, flags, bytecodeId);
}

DecompilationResult Decompiler::DecompileRobloxBytecode(const std::string &bytecode, DecompilerFlags flags) {
    auto robloxDecoder = Fission::RobloxClientDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &robloxDecoder, flags);
}

DecompilationResult Decompiler::DecompileRobloxBytecodeFromFile(const std::string &fileName, DecompilerFlags flags) {
    const auto readFile = readfile(std::filesystem::path(fileName), true);
    if (!readFile)
        return {"", "", "", DecompileResult::FailedToReadFile};

    return DecompileRobloxBytecode(*readFile, flags);
}
