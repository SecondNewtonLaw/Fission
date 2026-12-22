#include "Fission/Fission.hpp"

#include "Decompiler.hpp"
#include "Luau/Ast.h"
#include "Luau/Common.h"
#include "Luau/Compiler.h"
#include "Luau/Parser.h"

#include <algorithm>
#include <cctype>
#include <cstring>
#include <limits>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace Fission {
namespace {

    std::vector<Diagnostic> ParseDiagnostics(const std::vector<Luau::ParseError> &errors) {
        std::vector<Diagnostic> diagnostics;
        diagnostics.reserve(errors.size());
        for (const auto &error : errors) {
            const auto &begin = error.getLocation().begin;
            diagnostics.push_back(MakeDiagnostic(Diagnostic::Severity::Error, error.getMessage(), begin.line + 1, begin.column + 1));
        }
        return diagnostics;
    }

    bool IsValidIdentifier(std::string_view name) {
        if (name.empty())
            return false;
        const auto first = static_cast<unsigned char>(name[0]);
        if (!(std::isalpha(first) || name[0] == '_'))
            return false;
        for (const char character : name) {
            const auto unsignedCharacter = static_cast<unsigned char>(character);
            if (!(std::isalnum(unsignedCharacter) || character == '_'))
                return false;
        }
        return true;
    }

    bool IsReservedWord(std::string_view name) {
        static constexpr std::string_view kKeywords[] = {
            "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in", "local",
            "nil", "not", "or", "repeat", "return", "then", "true", "until", "while", "continue", "type", "export",
        };
        return std::ranges::find(kKeywords, name) != std::end(kKeywords);
    }

    bool IsReservedGlobal(std::string_view name) {
        static constexpr std::string_view kGlobals[] = {
            "_G", "_VERSION", "assert", "bit32", "buffer", "collectgarbage", "coroutine", "debug", "error", "game",
            "getfenv", "getmetatable", "ipairs", "math", "newproxy", "next", "os", "pairs", "pcall", "print",
            "rawequal", "rawget", "rawlen", "rawset", "require", "script", "select", "setfenv", "setmetatable",
            "string", "table", "tonumber", "tostring", "type", "typeof", "unpack", "utf8", "vector", "warn",
            "workspace", "xpcall",
        };
        return std::ranges::find(kGlobals, name) != std::end(kGlobals);
    }

    constexpr std::size_t kNoOffset = std::numeric_limits<std::size_t>::max();

    struct HintOwned {
        std::string callee;
        std::string suggestedName;
        std::string parameter;
        std::size_t argumentIndex = 0;
        bool isResult = false;
    };

    struct LocalBinding {
        Luau::AstLocal *local = nullptr;
        BindingKind kind = BindingKind::Local;
        std::string name;
        std::string inferredType;
        std::string enclosingFunction;
        std::vector<Luau::Location> uses;
        std::vector<HintOwned> hints;
        std::size_t readCount = 0;
        std::size_t writeCount = 0;
        std::size_t scopeDepth = 0;
        std::size_t declFunctionDepth = 0;
        bool captured = false;
        bool immutable = false;
        bool exported = false;
    };

    struct GlobalBinding {
        std::string name;
        std::vector<Luau::Location> uses;
        std::size_t readCount = 0;
        std::size_t writeCount = 0;
    };

    Luau::AstExpr *UnwrapExpression(Luau::AstExpr *expression) {
        while (expression && expression->is<Luau::AstExprGroup>())
            expression = expression->as<Luau::AstExprGroup>()->expr;
        return expression;
    }

    std::string CalleePath(Luau::AstExpr *expression) {
        expression = UnwrapExpression(expression);
        if (!expression)
            return {};
        if (auto *local = expression->as<Luau::AstExprLocal>())
            return local->local && local->local->name.value ? local->local->name.value : "";
        if (auto *global = expression->as<Luau::AstExprGlobal>())
            return global->name.value ? global->name.value : "";
        if (auto *index = expression->as<Luau::AstExprIndexName>()) {
            std::string base = CalleePath(index->expr);
            if (base.empty() || !index->index.value)
                return {};
            return base + (index->op == ':' ? ":" : ".") + index->index.value;
        }
        return {};
    }

    bool MatchesCallee(std::string_view pattern, std::string_view actual) {
        if (pattern.empty() || actual.empty())
            return false;
        if (pattern == actual)
            return true;
        if (pattern.front() == ':')
            return actual.size() >= pattern.size() && actual.ends_with(pattern);
        if (pattern.starts_with("*.") && pattern.size() > 2) {
            const auto suffix = pattern.substr(1);
            return actual.size() >= suffix.size() && actual.ends_with(suffix);
        }
        return false;
    }

    std::string TypeName(Luau::AstType *type) {
        if (auto *reference = type ? type->as<Luau::AstTypeReference>() : nullptr) {
            if (!reference->name.value)
                return {};
            if (reference->prefix && reference->prefix->value)
                return std::string(reference->prefix->value) + "." + reference->name.value;
            return reference->name.value;
        }
        return {};
    }

    class SourceRenameVisitor final : public Luau::AstVisitor {
      public:
        SourceRenameVisitor(const RenameOptions &options, std::vector<const RenameSignature *> &signatures,
                            std::unordered_map<Luau::AstLocal *, LocalBinding> &bindings, std::vector<Luau::AstLocal *> &bindingOrder,
                            std::unordered_map<std::string, GlobalBinding> &globals, std::unordered_set<std::string> &allNames)
            : m_options(options), m_signatures(signatures), m_bindings(bindings), m_bindingOrder(bindingOrder), m_globals(globals),
              m_allNames(allNames) {}

        bool visit(Luau::AstExprFunction *node) override {
            if (!node)
                return true;
            if (node->self)
                m_allNames.insert("self");
            const std::string declaration = std::exchange(m_pendingDeclaration, {});
            const std::size_t functionDepth = m_functionStack.size() + 1;
            std::string functionName = node->debugname.value ? node->debugname.value : "";
            if (functionName.empty())
                functionName = declaration.empty() ? "<anonymous>" : declaration;
            RecordSignatureParameters(declaration, *node, functionDepth, functionName);
            m_functionStack.push_back(functionName);
            if (node->body)
                node->body->visit(this);
            m_functionStack.pop_back();
            return false;
        }

        bool visit(Luau::AstStatLocalFunction *node) override {
            if (!node)
                return true;
            if (node->name) {
                auto &binding = RecordLocal(node->name, BindingKind::Local, functionDepth(), CurrentFunction());
                binding.immutable = node->isConst || node->name->isConst;
                binding.exported = node->name->isExported;
            }
            if (node->func) {
                const std::string previous = std::exchange(m_pendingDeclaration, node->name && node->name->name.value ? node->name->name.value : "");
                node->func->visit(this);
                m_pendingDeclaration = previous;
            }
            return false;
        }

        bool visit(Luau::AstStatFunction *node) override {
            if (!node)
                return true;
            const std::string path = CalleePath(node->name);
            if (node->name) {
                m_writtenExpressions.insert(node->name);
                node->name->visit(this);
            }
            if (node->func) {
                const std::string previous = std::exchange(m_pendingDeclaration, path);
                node->func->visit(this);
                m_pendingDeclaration = previous;
            }
            return false;
        }

        bool visit(Luau::AstStatLocal *node) override {
            if (!node)
                return true;
            for (std::size_t index = 0; index < node->vars.size; ++index)
                if (node->vars.data[index]) {
                    auto &binding = RecordLocal(node->vars.data[index], BindingKind::Local, functionDepth(), CurrentFunction());
                    binding.immutable = node->isConst || node->vars.data[index]->isConst;
                    binding.exported = node->isExported || node->vars.data[index]->isExported;
                }
            for (std::size_t index = 0; index < node->values.size && index < node->vars.size; ++index)
                ApplyResultHints(node->vars.data[index], node->values.data[index]);
            return true;
        }

        bool visit(Luau::AstStatFor *node) override {
            if (!node)
                return true;
            if (node->var) {
                auto &binding = RecordLocal(node->var, BindingKind::LoopVariable, functionDepth(), CurrentFunction());
                binding.immutable = true;
            }
            return true;
        }

        bool visit(Luau::AstStatForIn *node) override {
            if (!node)
                return true;
            for (std::size_t index = 0; index < node->vars.size; ++index)
                if (node->vars.data[index]) {
                    auto &binding = RecordLocal(node->vars.data[index], BindingKind::LoopVariable, functionDepth(), CurrentFunction());
                    binding.immutable = true;
                }
            return true;
        }

        bool visit(Luau::AstStatAssign *node) override {
            if (!node)
                return true;
            for (std::size_t index = 0; index < node->vars.size && index < node->values.size; ++index)
                ApplyResultHint(node->vars.data[index], node->values.data[index]);
            for (std::size_t index = 0; index < node->vars.size; ++index)
                if (node->vars.data[index])
                    m_writtenExpressions.insert(node->vars.data[index]);
            return true;
        }

        bool visit(Luau::AstStatCompoundAssign *node) override {
            if (node && node->var)
                m_writtenExpressions.insert(node->var);
            return true;
        }

        bool visit(Luau::AstStatClass *node) override {
            if (node && node->declModifier != Luau::AstStatClass::DeclModifier::None && node->localName) {
                auto &binding = RecordLocal(node->localName, BindingKind::Local, functionDepth(), CurrentFunction());
                binding.immutable = node->declModifier == Luau::AstStatClass::DeclModifier::Const;
                binding.exported = node->declModifier == Luau::AstStatClass::DeclModifier::Export;
            }
            return true;
        }

        bool visit(Luau::AstExprLocal *node) override {
            if (!node || !node->local)
                return true;
            const auto found = m_bindings.find(node->local);
            if (found != m_bindings.end()) {
                auto &binding = found->second;
                binding.uses.push_back(node->location);
                binding.captured = binding.captured || node->upvalue || binding.declFunctionDepth < functionDepth();
                if (m_writtenExpressions.contains(node))
                    ++binding.writeCount;
                else
                    ++binding.readCount;
            }
            return true;
        }

        bool visit(Luau::AstExprGlobal *node) override {
            if (node && node->name.value) {
                const std::string &name = node->name.value;
                m_allNames.insert(name);
                if (m_options.renameGlobals) {
                    auto &global = m_globals[name];
                    global.name = name;
                    global.uses.push_back(node->location);
                    if (m_writtenExpressions.contains(node))
                        ++global.writeCount;
                    else
                        ++global.readCount;
                }
            }
            return true;
        }

        bool visit(Luau::AstExprCall *node) override {
            if (!node)
                return true;
            const std::string path = CalleePath(node->func);
            if (!path.empty()) {
                for (const auto *signaturePointer : m_signatures) {
                    const auto &signature = *signaturePointer;
                    if (!MatchesCallee(signature.callee, path))
                        continue;
                    for (std::size_t index = 0; index < node->args.size && index < signature.parameters.size(); ++index) {
                        const auto &parameter = signature.parameters[index];
                        if (parameter.empty())
                            continue;
                        Luau::AstExpr *argument = UnwrapExpression(node->args.data[index]);
                        auto *local = argument ? argument->as<Luau::AstExprLocal>() : nullptr;
                        if (local && local->local)
                            AddHint(local->local, HintOwned{signature.callee, parameter, parameter, index, false});
                    }
                }
            }
            return true;
        }

        std::size_t functionDepth() const { return m_functionStack.size(); }

        std::string CurrentFunction() const { return m_functionStack.empty() ? std::string("<chunk>") : m_functionStack.back(); }

      private:
        void AddHint(Luau::AstLocal *local, HintOwned hint) {
            if (!local)
                return;
            auto found = m_bindings.find(local);
            if (found == m_bindings.end())
                return;
            found->second.hints.push_back(std::move(hint));
        }

        LocalBinding &RecordLocal(Luau::AstLocal *local, BindingKind kind, std::size_t depth, const std::string &functionName) {
            auto [found, inserted] = m_bindings.try_emplace(local);
            auto &binding = found->second;
            if (inserted) {
                binding.local = local;
                binding.kind = kind;
                binding.name = local->name.value ? local->name.value : "";
                binding.inferredType = TypeName(local->annotation);
                binding.enclosingFunction = functionName;
                binding.declFunctionDepth = depth;
                binding.scopeDepth = depth;
                binding.immutable = local->isConst;
                binding.exported = local->isExported;
                m_allNames.insert(binding.name);
                m_bindingOrder.push_back(local);
            }
            return binding;
        }

        void RecordSignatureParameters(const std::string &declaration, Luau::AstExprFunction &function, std::size_t depth, const std::string &functionName) {
            for (std::size_t index = 0; index < function.args.size; ++index)
                if (function.args.data[index])
                    RecordLocal(function.args.data[index], BindingKind::Parameter, depth, functionName);
            if (declaration.empty())
                return;
            for (const auto *signaturePointer : m_signatures) {
                const auto &signature = *signaturePointer;
                if (!MatchesCallee(signature.callee, declaration))
                    continue;
                for (std::size_t index = 0; index < function.args.size && index < signature.parameters.size(); ++index) {
                    const auto &parameter = signature.parameters[index];
                    if (parameter.empty() || !function.args.data[index])
                        continue;
                    AddHint(function.args.data[index], HintOwned{signature.callee, parameter, parameter, index, false});
                }
            }
        }

        void ApplyResultHints(Luau::AstLocal *target, Luau::AstExpr *value) {
            if (!target)
                return;
            RecordLocal(target, BindingKind::Local, functionDepth(), CurrentFunction());
            ApplyResultHintToBinding(target, value);
        }

        void ApplyResultHint(Luau::AstExpr *target, Luau::AstExpr *value) {
            auto *local = target ? UnwrapExpression(target)->as<Luau::AstExprLocal>() : nullptr;
            if (local && local->local)
                ApplyResultHintToBinding(local->local, value);
        }

        void ApplyResultHintToBinding(Luau::AstLocal *local, Luau::AstExpr *value) {
            value = UnwrapExpression(value);
            auto *call = value ? value->as<Luau::AstExprCall>() : nullptr;
            if (!call)
                return;
            const std::string path = CalleePath(call->func);
            if (path.empty())
                return;
            for (const auto *signaturePointer : m_signatures) {
                const auto &signature = *signaturePointer;
                if (signature.result && MatchesCallee(signature.callee, path))
                    AddHint(local, HintOwned{signature.callee, *signature.result, {}, 0, true});
            }
        }

        const RenameOptions &m_options;
        std::vector<const RenameSignature *> &m_signatures;
        std::unordered_map<Luau::AstLocal *, LocalBinding> &m_bindings;
        std::vector<Luau::AstLocal *> &m_bindingOrder;
        std::unordered_map<std::string, GlobalBinding> &m_globals;
        std::unordered_set<std::string> &m_allNames;
        std::vector<std::string> m_functionStack;
        std::string m_pendingDeclaration;
        std::unordered_set<Luau::AstExpr *> m_writtenExpressions;
    };

    struct TextEdit {
        std::size_t begin = 0;
        std::size_t end = 0;
        std::string replacement;
    };

    std::vector<std::size_t> ComputeLineStarts(std::string_view source) {
        std::vector<std::size_t> starts{0};
        for (std::size_t index = 0; index < source.size(); ++index)
            if (source[index] == '\n')
                starts.push_back(index + 1);
        return starts;
    }

    std::size_t OffsetOf(std::string_view source, const std::vector<std::size_t> &lineStarts, Luau::Position position) {
        if (position.line == std::numeric_limits<unsigned int>::max() || position.line >= lineStarts.size())
            return kNoOffset;
        const std::size_t offset = lineStarts[position.line] + position.column;
        return offset <= source.size() ? offset : kNoOffset;
    }

    // One edit for each place that spells the name, or none: a variable renamed in part is two variables.
    bool AppendEdits(std::vector<TextEdit> &edits, std::string_view source, const std::vector<std::size_t> &lineStarts,
                     const std::vector<Luau::Location> &places, std::string_view oldName, std::string_view newName) {
        const std::size_t before = edits.size();
        for (const auto &place : places) {
            const std::size_t begin = OffsetOf(source, lineStarts, place.begin);
            const std::size_t end = OffsetOf(source, lineStarts, place.end);
            if (begin == kNoOffset || end == kNoOffset || end < begin || source.substr(begin, end - begin) != oldName) {
                edits.resize(before);
                return false;
            }
            edits.push_back({begin, end, std::string(newName)});
        }
        return true;
    }

    template <class Callback> void ForEachHint(const std::vector<HintOwned> &owned, Callback &&callback) {
        std::vector<RenameHint> hints;
        hints.reserve(owned.size());
        for (const auto &hint : owned)
            hints.push_back({hint.callee, hint.suggestedName, hint.parameter, hint.argumentIndex, hint.isResult});
        callback(hints);
    }

    Result<RenameResult> RenameSourceImpl(std::string_view source, const RenameOptions &options) {
        Luau::Allocator allocator;
        Luau::AstNameTable names(allocator);
        Luau::ParseResult parsed = Luau::Parser::parse(source.data(), source.size(), names, allocator, Luau::ParseOptions{});
        if (!parsed.errors.empty())
            return (MakeError(ErrorCode::InvalidSource, "Luau source failed to parse", ParseDiagnostics(parsed.errors)));
        if (!parsed.root)
            return (MakeError(ErrorCode::InvalidSource, "Luau source produced no syntax tree"));

        std::unordered_map<Luau::AstLocal *, LocalBinding> bindings;
        std::vector<Luau::AstLocal *> bindingOrder;
        std::unordered_map<std::string, GlobalBinding> globals;
        std::unordered_set<std::string> allNames;
        std::vector<const RenameSignature *> signatures;
        signatures.reserve(options.signatures.size() + (options.extension ? options.extension->Signatures().size() : 0));
        for (const auto &signature : options.signatures)
            signatures.push_back(&signature);
        if (options.extension)
            for (const auto &signature : options.extension->Signatures())
                signatures.push_back(&signature);
        SourceRenameVisitor visitor(options, signatures, bindings, bindingOrder, globals, allNames);
        parsed.root->visit(&visitor);

        const auto lineStarts = ComputeLineStarts(source);
        std::vector<TextEdit> edits;
        std::unordered_set<std::string> claimed;
        std::size_t renamedBindings = 0;

        for (Luau::AstLocal *local : bindingOrder) {
            auto found = bindings.find(local);
            if (found == bindings.end())
                continue;
            const auto &binding = found->second;
            if (binding.name.empty())
                continue;
            const bool kindEnabled = binding.kind == BindingKind::Parameter ? options.renameParameters
                                       : binding.kind == BindingKind::LoopVariable ? options.renameLoopVariables
                                       : options.renameLocals;
            if (!kindEnabled || (binding.captured && !options.renameUpvalues))
                continue;
            if (options.preserveLeadingUnderscore && binding.name.starts_with('_'))
                continue;
            if (options.preserveExportedNames && binding.exported)
                continue;

            std::optional<std::string> candidate;
            ForEachHint(binding.hints, [&](const std::vector<RenameHint> &hints) {
                const BindingInfo info{
                    binding.kind,
                    binding.name,
                    hints.empty() ? std::string_view{} : hints.front().suggestedName,
                    binding.inferredType,
                    binding.enclosingFunction,
                    binding.readCount,
                    binding.writeCount,
                    binding.scopeDepth,
                    binding.captured,
                    binding.immutable,
                    binding.exported,
                    hints,
                };
                if (options.extension) {
                    auto suggestion = options.extension->SuggestName(info);
                    if (suggestion)
                        candidate = std::move(*suggestion);
                }
                if (!candidate && !hints.empty()) {
                    for (const auto &hint : hints)
                        if (!hint.suggestedName.empty()) {
                            candidate = std::string(hint.suggestedName);
                            break;
                        }
                }
            });
            if (!candidate || *candidate == binding.name)
                continue;
            if (!IsValidIdentifier(*candidate) || IsReservedWord(*candidate) || IsReservedGlobal(*candidate))
                continue;
            if (allNames.contains(*candidate) || claimed.contains(*candidate))
                continue;

            std::vector<Luau::Location> places{binding.local->location};
            places.insert(places.end(), binding.uses.begin(), binding.uses.end());
            if (AppendEdits(edits, source, lineStarts, places, binding.name, *candidate)) {
                claimed.insert(*candidate);
                ++renamedBindings;
            }
        }

        if (options.renameGlobals) {
            for (const auto &[name, global] : globals) {
                if (IsReservedGlobal(name) || IsReservedWord(name))
                    continue;
                if (options.preserveLeadingUnderscore && name.starts_with('_'))
                    continue;
                const BindingInfo info{BindingKind::Global, name, {}, {}, "<chunk>", global.readCount, global.writeCount, 0, false, false, false, {}};
                if (!options.extension)
                    continue;
                auto suggestion = options.extension->SuggestName(info);
                if (!suggestion || *suggestion == name)
                    continue;
                if (!IsValidIdentifier(*suggestion) || IsReservedWord(*suggestion) || IsReservedGlobal(*suggestion))
                    continue;
                if (allNames.contains(*suggestion) || claimed.contains(*suggestion))
                    continue;
                if (AppendEdits(edits, source, lineStarts, global.uses, name, *suggestion)) {
                    claimed.insert(*suggestion);
                    ++renamedBindings;
                }
            }
        }

        if (edits.empty())
            return RenameResult{std::string(source), 0, {}};

        std::ranges::sort(edits, [](const TextEdit &left, const TextEdit &right) {
            if (left.begin != right.begin)
                return left.begin < right.begin;
            return left.end < right.end;
        });
        edits.erase(std::unique(edits.begin(), edits.end(), [](const TextEdit &left, const TextEdit &right) {
                        return left.begin == right.begin && left.end == right.end && left.replacement == right.replacement;
                    }),
                    edits.end());

        std::string result;
        result.reserve(source.size());
        std::size_t cursor = 0;
        for (const auto &edit : edits) {
            if (edit.begin < cursor)
                continue;
            result.append(source.substr(cursor, edit.begin - cursor));
            result.append(edit.replacement);
            cursor = edit.end;
        }
        result.append(source.substr(cursor));
        return RenameResult{std::move(result), renamedBindings, {}};
    }

    bool HasRenameWork(const RenameOptions &options) {
        return options.extension || !options.signatures.empty();
    }

    DecompilerFlags MapDecompileFlags(const DecompileOptions &options) {
        DecompilerFlags flags = static_cast<DecompilerFlags>(0);
        if (options.inferTypes)
            flags |= DecompilerFlags::InferTypes;
        if (options.inferRobloxTypes)
            flags |= DecompilerFlags::InferRobloxTypes;
        if (options.autoNameVariables)
            flags |= DecompilerFlags::AutoNameVariables;
        if (options.recoverInlinedCalls)
            flags |= DecompilerFlags::RecoverInline;
        if (options.rerollLoops)
            flags |= DecompilerFlags::RerollLoops;
        if (options.optimizeIR)
            flags |= DecompilerFlags::OptimizeIR;
        if (options.omitComments)
            flags |= DecompilerFlags::OmitFissionComments;
        if (options.captureCFG)
            flags |= DecompilerFlags::CaptureCFGGraph;
        if (options.captureAST)
            flags |= DecompilerFlags::CaptureAST;
        if (options.debugNotes)
            flags |= DecompilerFlags::FissionDebugNotes;
        if (options.rewriters.preset == RewriterPreset::Default)
            flags |= DecompilerFlags::VanillaEnvironment;
        return flags;
    }

    Error MapDecompileError(const DecompilationResult &result) {
        ErrorCode code = ErrorCode::DecompileFailed;
        if (result.resultCode == DecompileResult::FailedToDeserialize)
            code = ErrorCode::InvalidBytecode;
        else if (result.resultCode == DecompileResult::FailedToReadFile)
            code = ErrorCode::InvalidArgument;
        std::string message = result.errorMessage.empty() ? "Decompilation failed" : result.errorMessage;
        return MakeError(code, std::move(message));
    }

    Result<DecompiledModule> DecompileImpl(std::string_view bytecode, const DecompileOptions &options) {
        if (options.budget <= std::chrono::milliseconds{0})
            return (MakeError(ErrorCode::InvalidArgument, "Decompile budget must be positive"));
        if (bytecode.empty())
            return (MakeError(ErrorCode::InvalidBytecode, "Bytecode input is empty"));

        DecompilerSettings settings(MapDecompileFlags(options));
        auto decompiler = std::make_unique<::Decompiler>();
        decompiler->SetDecompileBudget(options.budget);
        const auto start = std::chrono::steady_clock::now();
        const std::string bytecodeString(bytecode);
        DecompilationResult result = options.format == BytecodeFormat::Roblox
                                         ? decompiler->DecompileRobloxBytecode(bytecodeString, settings, options.rewriters)
                                         : decompiler->DecompileVanillaBytecode(bytecodeString, settings, options.rewriters);
        const auto end = std::chrono::steady_clock::now();
        if (result.resultCode != DecompileResult::Success)
            return (MapDecompileError(result));

        DecompiledModule module;
        module.source = std::move(result.decompilationOutput);
        module.ir = std::move(result.irOutput);
        module.cfgDot = std::move(result.cfgGraph);
        module.astJson = std::move(result.astJson);
        module.debugNotes = std::move(result.debugNotes);
        module.timing = std::move(result.timingStatistics);
        module.stats.total = std::chrono::duration_cast<std::chrono::milliseconds>(end - start);
        if (!result.errorMessage.empty())
            module.diagnostics.push_back(MakeDiagnostic(Diagnostic::Severity::Warning, std::move(result.errorMessage)));

        if (HasRenameWork(options.rename)) {
            auto renamed = RenameSourceImpl(module.source, options.rename);
            if (!renamed)
                return (renamed.error());
            module.source = std::move(renamed->source);
            module.diagnostics.insert(module.diagnostics.end(), renamed->diagnostics.begin(), renamed->diagnostics.end());
        }
        return module;
    }

    DecompileOptions OptimizationDecompileOptions(const OptimizationOptions &options) {
        DecompileOptions decompile;
        decompile.optimizeIR = true;
        decompile.inferTypes = options.inferTypes;
        decompile.recoverInlinedCalls = options.recoverInlinedCalls;
        decompile.rerollLoops = options.foldLoops;
        decompile.omitComments = true;
        decompile.rewriters = options.rewriters;
        return decompile;
    }

    Result<OptimizationResult> OptimizeFromModule(DecompiledModule module, std::chrono::milliseconds elapsed) {
        OptimizationResult result;
        result.ir = std::move(module.ir);
        result.source = std::move(module.source);
        result.timing = std::move(module.timing);
        result.diagnostics = std::move(module.diagnostics);
        result.stats.elapsed = elapsed;
        result.stats.passesRun = 1;
        return result;
    }

} // namespace

Result<Compilation> CompileSource(std::string_view source, const CompileOptions &options) {
    if (options.optimizationLevel < 0 || options.optimizationLevel > 2 || options.debugLevel < 0 || options.debugLevel > 2)
        return (MakeError(ErrorCode::InvalidArgument, "Compile optimization and debug levels must be between 0 and 2 inclusive"));

    try {
        Luau::CompileOptions compileOptions;
        compileOptions.optimizationLevel = options.optimizationLevel;
        compileOptions.debugLevel = options.debugLevel;
        std::string bytecode = Luau::compile(std::string(source), compileOptions);
        if (bytecode.empty() || bytecode.front() == '\0') {
            std::vector<Diagnostic> diagnostics;
            {
                Luau::Allocator allocator;
                Luau::AstNameTable names(allocator);
                Luau::ParseResult parsed = Luau::Parser::parse(source.data(), source.size(), names, allocator, Luau::ParseOptions{});
                diagnostics = ParseDiagnostics(parsed.errors);
            }
            std::string message = bytecode.size() > 1 ? bytecode.substr(1) : "Luau compilation failed";
            return (MakeError(diagnostics.empty() ? ErrorCode::CompileFailed : ErrorCode::InvalidSource, std::move(message), std::move(diagnostics)));
        }
        Compilation compilation;
        compilation.bytecode.resize(bytecode.size());
        std::memcpy(compilation.bytecode.data(), bytecode.data(), bytecode.size());
        return compilation;
    } catch (const Luau::ParseErrors &error) {
        return (MakeError(ErrorCode::InvalidSource, error.what(), ParseDiagnostics(error.getErrors())));
    } catch (const std::exception &error) {
        return (MakeError(ErrorCode::CompileFailed, error.what()));
    } catch (...) {
        return (MakeError(ErrorCode::CompileFailed, "Luau compilation failed"));
    }
}

Result<DecompiledModule> Decompile(std::span<const std::byte> bytecode, const DecompileOptions &options) {
    return DecompileImpl(std::string_view(reinterpret_cast<const char *>(bytecode.data()), bytecode.size()), options);
}

Result<DecompiledModule> DecompileSource(std::string_view source, const DecompileOptions &options, const CompileOptions &compile) {
    auto compilation = CompileSource(source, compile);
    if (!compilation)
        return (compilation.error());
    return DecompileImpl(std::string_view(reinterpret_cast<const char *>(compilation->bytecode.data()), compilation->bytecode.size()), options);
}

Result<RenameResult> RenameSource(std::string_view source, const RenameOptions &options) { return RenameSourceImpl(source, options); }

Result<OptimizationResult> OptimizeIR(std::span<const std::byte> bytecode, const OptimizationOptions &options, BytecodeFormat format) {
    auto decompileOptions = OptimizationDecompileOptions(options);
    decompileOptions.format = format;
    const auto start = std::chrono::steady_clock::now();
    auto module = Decompile(bytecode, decompileOptions);
    const auto end = std::chrono::steady_clock::now();
    if (!module)
        return (module.error());
    return OptimizeFromModule(std::move(*module), std::chrono::duration_cast<std::chrono::milliseconds>(end - start));
}

Result<OptimizationResult> OptimizeSource(std::string_view source, const OptimizationOptions &options, const CompileOptions &compile) {
    auto compilation = CompileSource(source, compile);
    if (!compilation)
        return (compilation.error());
    return OptimizeIR(compilation->bytecode, options, BytecodeFormat::Vanilla);
}

} // namespace Fission
