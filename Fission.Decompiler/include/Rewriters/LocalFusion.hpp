// Fuses a single-use generated temporary into the adjacent statement that reads it.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/ReadPlace.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeadCodeSupport.hpp"
#include "Rewriters/DeepChainSplitter.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

class LocalFusion : public ASTRewriter {
  public:
    explicit LocalFusion(bool allowShuffledTemporaries = false) : m_allowShuffledTemporaries(allowShuffledTemporaries) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        m_model.reset();
        m_map.reset();
        m_gone.clear();
        m_firstRead.clear();
        m_removed.clear();
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        if (stmts.size() < 2)
            return;
        bool found = false;
        for (size_t index = 0; index + 1 < stmts.size() && !found; ++index)
            found = TemporaryAt(stmts, index).has_value() || ResultsOf(stmts[index]);
        if (!found)
            return;
        const auto block = SpanOf(stmts);
        // a fusion rewrites only its consumer, so the scan resumes at the statement now feeding that consumer
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t i = 0; i + 1 < stmts.size();) {
                if (TryFuseAt(stmts, i, block)) {
                    changed = true;
                    i = i == 0 ? 0 : i - 1;
                } else {
                    ++i;
                }
            }
        }
    }

  private:
    using ScopeMap = Fission::ScopeMap;
    using Span = ScopeMap::Span;

    // a statement that only gives a generated name its value
    struct Temporary {
        std::shared_ptr<Expression> name, value;
        // the name is declared elsewhere
        bool assigned = false;
        // proven no local of the source
        bool proven = false;
    };

    struct Reached {
        const ScopeMap::Occurrence *read = nullptr;
        // the later statement of the block that stores over the value
        std::optional<size_t> rebind;
    };

    struct Place : Fission::ReadPlace {
        // part of what the statement assigns to
        bool target = false;
        // all of what it assigns
        bool stored = false;
    };

    bool m_allowShuffledTemporaries = false;
    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // The program before the first fusion. A fusion takes a store and its read out and moves a value past nothing but them, so
    // every name left still means what it did and every count but the temporary's holds.
    std::optional<ScopeMap> m_map;
    // by occurrence: fused away
    std::vector<bool> m_gone;
    // by binding: its occurrences before this one are gone or are no reads
    std::vector<size_t> m_firstRead;
    // the map tells nodes apart by address, so none is freed
    std::vector<std::shared_ptr<Statement>> m_removed;
    std::optional<Fission::EffectModel> m_model;
    uint32_t m_modelFunction = 0;

    const ScopeMap &Map() {
        if (!m_map) {
            m_map.emplace(*m_root);
            m_gone.assign(m_map->Occurrences().size(), false);
            m_firstRead.assign(m_map->Bindings().size(), 0);
        }
        return *m_map;
    }

    const Fission::EffectModel &ModelOf(uint32_t function) {
        if (!m_model || m_modelFunction != function) {
            m_model.emplace(Map(), function);
            m_modelFunction = function;
        }
        return *m_model;
    }

    std::optional<Span> SpanOf(const std::vector<std::shared_ptr<Statement>> &stmts) {
        const auto first = Map().SpanOf(stmts.front().get()), last = Map().SpanOf(stmts.back().get());
        if (!first || !last)
            return std::nullopt;
        return Span{first->begin, last->end};
    }

    static bool IsGeneratedTemp(std::string_view name) {
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        for (const char character : name)
            if (!std::isalnum(static_cast<unsigned char>(character)) && character != '_')
                return false;
        return true;
    }

    std::optional<Temporary> TemporaryAt(const std::vector<std::shared_ptr<Statement>> &stmts, size_t index) const {
        const auto &statement = stmts[index], &consumer = stmts[index + 1];
        if (!statement || !consumer)
            return std::nullopt;
        Temporary temporary;
        const auto *declaration = NodeAs<VariableDeclarationNode>(statement);
        if (declaration) {
            if (declaration->type.has_value() || declaration->bExported || !declaration->extraIdentifiers.empty())
                return std::nullopt;
            temporary = {declaration->identifier, declaration->value};
        } else if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement)) {
            if (!assignment->extraLeft.empty())
                return std::nullopt;
            temporary = {assignment->left, assignment->right, true};
        } else if (const auto *expression = NodeAs<ExpressionStatementNode>(statement)) {
            // `local x = f()` is a call carrying the name of its result
            const auto *call = NodeAs<CallExpressionNode>(expression->expression);
            const auto *method = NodeAs<NameCallExpressionNode>(expression->expression);
            if (call && call->rets.size() == 1 && !call->bSpreadsVarArgs)
                temporary = {call->rets.front(), expression->expression, !call->bIsLocalDeclaration};
            else if (method && method->rets.size() == 1)
                temporary = {method->rets.front(), expression->expression, !method->bIsLocalDeclaration};
        }
        const auto *local = NodeAs<IdentifierExpressionNode>(temporary.name);
        if (!temporary.value || !local || !local->identifier)
            return std::nullopt;
        const auto &identifier = *local->identifier;
        temporary.proven = identifier.bTemporary;
        // a call's result kept in a name is a local of the source as much as a temporary
        if (!m_allowShuffledTemporaries && !temporary.proven && statement->nodeKind == ASTNodeKind::ExpressionStatement &&
            (consumer->nodeKind != ASTNodeKind::ForNumeric || NodeAs<NameCallExpressionNode>(temporary.value)))
            return std::nullopt;
        if (!IsGeneratedTemp(identifier.name) && !(declaration && identifier.bSynthetic))
            return std::nullopt;
        // which register a value sits in says nothing once the allocator shuffles them
        if (!m_allowShuffledTemporaries && (identifier.bHeldRegister || (declaration && identifier.bCopiedMerge)))
            return std::nullopt;
        return temporary;
    }

    // Values that read well inside any expression; a call, closure or if-expression only in the plainest places.
    static bool IsSimpleTableValue(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::BinaryExpression) {
            const auto *field = static_cast<BinaryExpressionNode *>(expression.get());
            return field->op == "=" && IsSimpleTableValue(field->right);
        }
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return true;
        if (expression->nodeKind != ASTNodeKind::LiteralValue)
            return false;
        const auto table = AsLiteral<TableLiteralNode>(expression);
        return !table || std::ranges::all_of(table->expressions, IsSimpleTableValue);
    }

    static bool IsMovableValue(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            return true;
        case ASTNodeKind::LiteralValue:
            return IsSimpleTableValue(expression);
        case ASTNodeKind::MemberExpression: {
            const auto *member = static_cast<MemberExpressionNode *>(expression.get());
            return IsMovableValue(member->table) && IsMovableValue(member->key);
        }
        case ASTNodeKind::IndexExpression: {
            const auto *index = static_cast<IndexExpressionNode *>(expression.get());
            return IsMovableValue(index->left) && IsMovableValue(index->right);
        }
        case ASTNodeKind::UnaryExpression:
            return IsMovableValue(static_cast<UnaryExpressionNode *>(expression.get())->operand);
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            return IsMovableValue(binary->left) && IsMovableValue(binary->right);
        }
        default:
            return false;
        }
    }

    static bool IsScalarLiteral(const std::shared_ptr<Expression> &expression) {
        return expression->nodeKind == ASTNodeKind::LiteralValue && !AsLiteral<TableLiteralNode>(expression);
    }

    // `typeof(v)` and the like only look at `v`: the source idiom is `typeof(object.field)`
    static bool OnlyInspects(const CallExpressionNode &call) {
        const auto *callee = NodeAs<IdentifierExpressionNode>(call.callee);
        if (!callee || !callee->identifier)
            return false;
        const auto &name = callee->identifier->name;
        return name == "typeof" || name == "type" || name == "rawget" || name == "getmetatable";
    }

    static bool ReturnsFrozenTable(const std::shared_ptr<Statement> &statement) {
        const auto *ret = NodeAs<ReturnStatementNode>(statement);
        const auto *call = ret && ret->returnValues.size() == 1 ? NodeAs<CallExpressionNode>(ret->returnValues.front()) : nullptr;
        const auto *member = call ? NodeAs<MemberExpressionNode>(call->callee) : nullptr;
        const auto *root = member ? NodeAs<IdentifierExpressionNode>(member->table) : nullptr;
        const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        return root && root->identifier && root->identifier->name == "table" && key && key->value == "freeze";
    }

    // true once the operands evaluated first nest `limit` deep, counted the way DeepChainSplitter counts them
    static bool SpineReaches(const Expression *expression, size_t limit) {
        for (size_t depth = 0; expression; ++depth) {
            if (depth >= limit)
                return true;
            switch (expression->nodeKind) {
            case ASTNodeKind::BinaryExpression: {
                const auto *binary = static_cast<const BinaryExpressionNode *>(expression);
                expression = binary->op == ".." || binary->op == "^" ? nullptr : binary->left.get();
                break;
            }
            case ASTNodeKind::UnaryExpression:
                expression = static_cast<const UnaryExpressionNode *>(expression)->operand.get();
                break;
            case ASTNodeKind::MemberExpression:
                expression = static_cast<const MemberExpressionNode *>(expression)->table.get();
                break;
            case ASTNodeKind::IndexExpression:
                expression = static_cast<const IndexExpressionNode *>(expression)->left.get();
                break;
            default:
                expression = nullptr;
            }
        }
        return false;
    }

    // Values the source keeps on a line of their own before such a statement.
    static bool StaysApart(const Temporary &temporary, const std::shared_ptr<Statement> &consumer) {
        const auto &value = temporary.value;
        // `local x = ...` truncates the varargs; their spread in an expression compiles differently
        if (value->nodeKind == ASTNodeKind::VarArgExpression)
            return true;
        // a for header takes a call bound, or the copy of a local it stages anyway; other computed bounds read better as their own local
        if (!temporary.proven && consumer->nodeKind == ASTNodeKind::ForNumeric && value->nodeKind != ASTNodeKind::CallExpression &&
            value->nodeKind != ASTNodeKind::MethodCallExpression && value->nodeKind != ASTNodeKind::IdentifierExpression)
            return true;
        // `local t = {...}; for k, v in pairs(t)`, and an exported chunk's `local T = {...}; return table.freeze(T)`
        if (!temporary.proven && AsLiteral<TableLiteralNode>(value) && (consumer->nodeKind == ASTNodeKind::ForGeneral || ReturnsFrozenTable(consumer)))
            return true;
        // a chain the compiler cannot recurse through stays split at its temporaries
        return SpineReaches(value.get(), DeepChainSplitter::kChunk * 2);
    }

    static bool Reads(const ScopeMap::Occurrence &occurrence) {
        return occurrence.access == ScopeMap::Access::Read || occurrence.access == ScopeMap::Access::ReadWrite;
    }

    // `node = value` and nothing else
    static bool StoresAlone(const std::shared_ptr<Statement> &statement, const ASTNode *node) {
        if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement))
            return assignment->extraLeft.empty() && assignment->left.get() == node;
        const auto *expression = NodeAs<ExpressionStatementNode>(statement);
        if (!expression)
            return false;
        const auto alone = [&](const auto &call) { return !call.bIsLocalDeclaration && call.rets.size() == 1 && call.rets.front().get() == node; };
        if (const auto *call = NodeAs<CallExpressionNode>(expression->expression))
            return alone(*call);
        const auto *method = NodeAs<NameCallExpressionNode>(expression->expression);
        return method && alone(*method);
    }

    // The one read of a stored temporary by the statement after it, when that statement stores over it: `v = f(); v = v(x)`
    const ScopeMap::Occurrence *ReadByOverwriter(const std::vector<std::shared_ptr<Statement>> &stmts, size_t index, const ScopeMap::Occurrence &stored) {
        const auto &map = Map();
        const auto &all = map.Occurrences();
        const auto span = map.SpanOf(stmts[index + 1].get());
        if (!span)
            return nullptr;
        const auto &uses = map.Bindings()[stored.binding].occurrences;
        const ScopeMap::Occurrence *read = nullptr, *written = nullptr;
        for (auto use = std::ranges::upper_bound(uses, stored.at, {}, [&](uint32_t at) { return all[at].at; }); use != uses.end() && all[*use].at <= span->end;
             ++use) {
            if (m_gone[*use])
                continue;
            const auto &occurrence = all[*use];
            auto &slot = occurrence.access == ScopeMap::Access::Write ? written : read;
            if (slot || occurrence.access == ScopeMap::Access::ReadWrite)
                return nullptr;
            slot = &occurrence;
        }
        return read && written && StoresAlone(stmts[index + 1], written->node) ? read : nullptr;
    }

    // The one read that can see what statement `index` stores, when the store and the read can go together. A variable used on
    // after it must first be stored over in this block; that store then declares it.
    std::optional<Reached> OnlyRead(
        const std::vector<std::shared_ptr<Statement>> &stmts, size_t index, const ScopeMap::Occurrence &stored, bool assigned, const std::optional<Span> &block
    ) {
        const auto &map = Map();
        const auto &all = map.Occurrences();
        const auto &variable = map.Bindings()[stored.binding];
        const auto &uses = variable.occurrences;
        // a store to a local of this very block is that local's next value, not a temporary
        const bool declaredHere = block && variable.begin > block->begin && variable.declaration &&
                                  variable.declaration->nodeKind == ASTNodeKind::VariableDeclaration;
        if (assigned && (!block || declaredHere))
            return std::nullopt;
        const auto readAt = [&](size_t at) { return !m_gone[uses[at]] && Reads(all[uses[at]]); };
        size_t &first = m_firstRead[stored.binding];
        while (first < uses.size() && !readAt(first))
            ++first;
        if (first == uses.size())
            return std::nullopt;
        // a read above the store sees it the next time round
        const auto &read = all[uses[first]];
        if (read.access != ScopeMap::Access::Read || read.at < stored.at)
            return std::nullopt;
        size_t next = first + 1, last = uses.size() - 1;
        while (next < uses.size() && m_gone[uses[next]])
            ++next;
        while (last > first && !readAt(last))
            --last;
        if (next == uses.size() || (assigned && last == first))
            return Reached{&read, std::nullopt};
        const auto &store = all[uses[next]];
        if (store.access != ScopeMap::Access::Write || !block || all[uses[last]].at > block->end)
            return std::nullopt;
        for (size_t at = index + 2; at < stmts.size(); ++at)
            if (stmts[at].get() == store.statement)
                return StoresAlone(stmts[at], store.node) ? std::optional{Reached{&read, at}} : std::nullopt;
        return std::nullopt;
    }

    // Where the statement's own expressions, those it runs once and first, hold the read.
    static std::optional<Place> PlaceOf(const std::shared_ptr<Statement> &statement, const ASTNode *read) {
        Place place;
        bool found = false;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            auto *declaration = static_cast<VariableDeclarationNode *>(statement.get());
            found = declaration->extraIdentifiers.empty() && Fission::FindRead(declaration->value, read, place);
            break;
        }
        case ASTNodeKind::AssignmentStatement: {
            auto *assignment = static_cast<AssignmentStatementNode *>(statement.get());
            if (!assignment->extraLeft.empty())
                break;
            found = Fission::FindRead(assignment->right, read, place);
            place.stored = found && place.slot == &assignment->right;
            if (found)
                break;
            if (auto *index = NodeAs<IndexExpressionNode>(assignment->left))
                found = Fission::FindRead(index->left, read, place) || Fission::FindRead(index->right, read, place);
            else
                found = Fission::FindRead(assignment->left, read, place);
            place.target = found;
            break;
        }
        case ASTNodeKind::ExpressionStatement:
            found = Fission::FindRead(static_cast<ExpressionStatementNode *>(statement.get())->expression, read, place);
            break;
        case ASTNodeKind::CompoundAssignment:
            found = Fission::FindRead(static_cast<CompoundBinaryExpressionNode *>(statement.get())->right, read, place);
            break;
        case ASTNodeKind::ReturnExpression: {
            auto &values = static_cast<ReturnStatementNode *>(statement.get())->returnValues;
            for (size_t index = 0; index < values.size() && !found; ++index)
                if (Fission::FindRead(values[index], read, place)) {
                    found = true;
                    place.last = place.last || place.slot == &values.back();
                    place.plain = place.plain && index == 0;
                }
            break;
        }
        case ASTNodeKind::IfStatement:
            found = Fission::FindRead(static_cast<IfStatementNode *>(statement.get())->condition, read, place);
            break;
        case ASTNodeKind::ForNumeric: {
            auto *loop = static_cast<ForNumericNode *>(statement.get());
            found = Fission::FindRead(loop->startVariable, read, place) || Fission::FindRead(loop->maxIncreased, read, place) ||
                    Fission::FindRead(loop->increaseBy, read, place);
            break;
        }
        case ASTNodeKind::ForGeneral: {
            auto *loop = static_cast<ForGeneralNode *>(statement.get());
            found = Fission::FindRead(loop->generator, read, place) || Fission::FindRead(loop->state, read, place) ||
                    Fission::FindRead(loop->index, read, place);
            place.last = place.last || (!loop->index && place.slot == (loop->state ? &loop->state : &loop->generator));
            place.plain = false;
            break;
        }
        default:
            break;
        }
        return found ? std::optional{place} : std::nullopt;
    }

    // Whether the value may be computed where the statement after it reads it, and belongs there.
    bool FitsIn(
        const Temporary &temporary, const std::shared_ptr<Expression> &value, const std::shared_ptr<Statement> &consumer, const Place &place, uint32_t function
    ) {
        const auto &model = ModelOf(function);
        const bool copied = model.IsRegisterLocal(value);
        const auto arrival = model.Before(consumer, place.slot->get(), copied);
        if (!arrival)
            return false;
        // a literal or a copied local reads the same anywhere; a computed value only takes a place it is sure to reach first
        if (!copied && !IsScalarLiteral(value) &&
            (arrival->conditional || !arrival->before.Unnoticed() || (!place.plain && !temporary.proven && !IsMovableValue(value))))
            return false;
        return Fission::MaySwap(model.OfExpression(value), arrival->before);
    }

    void Declare(std::shared_ptr<Statement> &store) {
        if (const auto *assignment = NodeAs<AssignmentStatementNode>(store)) {
            m_removed.push_back(store);
            store = Fission::MakeShared<VariableDeclarationNode>(assignment->left, assignment->right);
        } else if (const auto *expression = NodeAs<ExpressionStatementNode>(store)) {
            if (auto *call = NodeAs<CallExpressionNode>(expression->expression))
                call->bIsLocalDeclaration = true;
            else if (auto *method = NodeAs<NameCallExpressionNode>(expression->expression))
                method->bIsLocalDeclaration = true;
        }
    }

    // the names `local a, b = f()` gives the values of a call or of `...`; null for any other statement
    static const std::vector<std::shared_ptr<Expression>> *ResultsOf(const std::shared_ptr<Statement> &statement) {
        const auto *expression = NodeAs<ExpressionStatementNode>(statement);
        const auto of = [](const auto *call) { return call && call->rets.size() > 1 && call->bIsLocalDeclaration ? &call->rets : nullptr; };
        if (!expression)
            return nullptr;
        const auto *results = of(NodeAs<CallExpressionNode>(expression->expression));
        return results ? results : of(NodeAs<NameCallExpressionNode>(expression->expression));
    }

    // `local a, b = f(); g(x, a, b)` for a `g` rebuilt from its inlined body that takes no more than those: `g(x, f())`; and
    // `for k in x, a, b do`, whose header takes three values: `for k in x, f() do`
    bool TrySpreadAt(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, const std::optional<Span> &block) {
        const auto *results = ResultsOf(stmts[index]);
        const auto consumer = stmts[index + 1];
        if (!results || !consumer)
            return false;
        const auto &map = Map();
        std::vector<const ScopeMap::Occurrence *> taken;
        for (const auto &result : *results) {
            const auto *name = NodeAs<IdentifierExpressionNode>(result);
            const auto *stored = map.Find(result.get());
            if (!name || !name->identifier || !name->identifier->bTemporary || !stored || stored->binding == ScopeMap::kNone || !map.IsPrivate(stored->binding))
                return false;
            const auto reached = OnlyRead(stmts, index, *stored, false, block);
            if (!reached || reached->rebind)
                return false;
            taken.insert(taken.end(), {stored, reached->read});
        }
        const auto place = PlaceOf(consumer, taken[1]->node);
        if (auto *loop = const_cast<ForGeneralNode *>(NodeAs<ForGeneralNode>(consumer)); place && loop) {
            const std::array header{&loop->generator, &loop->state, &loop->index};
            if (results->size() > header.size() || place->slot != header[header.size() - results->size()])
                return false;
            for (size_t at = 0; at < results->size(); ++at)
                if (header[header.size() - results->size() + at]->get() != taken[at * 2 + 1]->node)
                    return false;
            const auto value = OpenValueOf(stmts[index]);
            if (!FitsIn({results->front(), value, false, true}, value, consumer, *place, taken[0]->function))
                return false;
            for (size_t at = header.size() - results->size(); at < header.size(); ++at)
                m_removed.push_back(std::exchange(*header[at], nullptr));
            *place->slot = value;
            Forget(stmts, index, taken);
            return true;
        }
        if (!place || !place->argumentOf || place->argumentOf->recoveredFrom < 0)
            return false;
        auto &arguments = const_cast<CallExpressionNode *>(place->argumentOf)->arguments;
        const auto first = static_cast<size_t>(place->slot - arguments.data());
        const auto *function = Fission::FunctionOf(map, map.Of(place->argumentOf->callee));
        if (!function || function->bIsVarArg || arguments.size() != static_cast<size_t>(function->argumentCount) || first + results->size() != arguments.size())
            return false;
        for (size_t at = 0; at < results->size(); ++at)
            if (arguments[first + at].get() != taken[at * 2 + 1]->node)
                return false;
        const auto value = OpenValueOf(stmts[index]);
        if (!FitsIn({results->front(), value, false, true}, value, consumer, *place, taken[0]->function))
            return false;
        m_removed.insert(m_removed.end(), arguments.begin() + static_cast<std::ptrdiff_t>(first), arguments.end());
        arguments.resize(first);
        arguments.push_back(value);
        Forget(stmts, index, taken);
        return true;
    }

    // all the values of a statement ResultsOf() takes
    static std::shared_ptr<Expression> OpenValueOf(const std::shared_ptr<Statement> &statement) {
        const auto &expression = static_cast<ExpressionStatementNode *>(statement.get())->expression;
        const auto *call = NodeAs<CallExpressionNode>(expression);
        return call && call->bSpreadsVarArgs ? Fission::MakeShared<VarArgExpression>() : Fission::WithoutResults(expression);
    }

    // drops the statement at `index`, whose values and their reads `taken` names
    void Forget(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, const std::vector<const ScopeMap::Occurrence *> &taken) {
        for (const auto *occurrence : taken)
            m_gone[static_cast<size_t>(occurrence - Map().Occurrences().data())] = true;
        m_removed.push_back(stmts[index]);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
    }

    bool TryFuseAt(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, const std::optional<Span> &block) {
        if (TrySpreadAt(stmts, index, block))
            return true;
        const auto temporary = TemporaryAt(stmts, index);
        const auto consumer = stmts[index + 1];
        if (!temporary || StaysApart(*temporary, consumer))
            return false;
        const auto &map = Map();
        const auto *stored = map.Find(temporary->name.get());
        if (!stored || stored->binding == ScopeMap::kNone || !map.IsPrivate(stored->binding))
            return false;
        const auto *overwriter = temporary->proven ? ReadByOverwriter(stmts, index, *stored) : nullptr;
        const auto reached = overwriter ? std::optional{Reached{overwriter, index + 1}} : OnlyRead(stmts, index, *stored, temporary->assigned, block);
        const auto place = reached ? PlaceOf(consumer, reached->read->node) : std::nullopt;
        if (!place || (place->target && ((!m_allowShuffledTemporaries && !temporary->proven) || AsLiteral<TableLiteralNode>(temporary->value))))
            return false;
        // a declared local the source goes on to reuse stays declared, unless its first value is only passed along
        if (reached->rebind && !temporary->assigned && !temporary->proven && !place->stored && !(place->argumentOf && OnlyInspects(*place->argumentOf)))
            return false;
        const auto value = Fission::WithoutResults(temporary->value);
        if (!FitsIn(*temporary, value, consumer, *place, stored->function))
            return false;

        const auto *all = map.Occurrences().data();
        m_gone[static_cast<size_t>(stored - all)] = true;
        m_gone[static_cast<size_t>(reached->read - all)] = true;
        m_removed.push_back(stmts[index]);
        m_removed.push_back(*place->slot);
        *place->slot = place->last ? Fission::AdjustedToOne(value) : value;
        // the declaration moved into its reader, so the later store now introduces the local
        if (reached->rebind && !temporary->assigned)
            Declare(stmts[*reached->rebind]);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
        return true;
    }
};
