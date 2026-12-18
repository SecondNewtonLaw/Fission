//
// Created by Dottik on 18/12/2026.
//

// Rewrites a four-state tandem dispatcher into the loop it encodes:
// state 2 seeds a boolean arm, states 1 and 3 run the two arms and toggle through state 4.

#pragma once
#include "Rewriters/LibraryIdiomFolder.hpp"

class TandemLoopFolder : private LibraryIdiomFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        Walk(statements);
    }

  private:
    using Statements = std::vector<std::shared_ptr<Statement>>;

    static bool Named(const std::shared_ptr<Expression> &expression, const std::string &name) {
        const auto *named = NameOf(expression);
        return named && *named == name;
    }

    static std::shared_ptr<Expression> Negated(const std::shared_ptr<Expression> &expression) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression); unary && unary->op == "not ")
            return unary->operand;
        return Fission::MakeShared<UnaryExpressionNode>("not ", expression);
    }

    static bool ToggleIncrement(const std::shared_ptr<Statement> &statement, std::string &name) {
        const auto compound = [&]() -> std::shared_ptr<CompoundBinaryExpressionNode> {
            if (const auto direct = NodeCast<CompoundBinaryExpressionNode>(statement))
                return direct;
            if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement))
                return NodeCast<CompoundBinaryExpressionNode>(wrapped->expression);
            return nullptr;
        }();
        if (!compound || compound->op != "+")
            return false;
        const auto *target = NameOf(compound->left);
        const auto step = Literal(compound->right);
        if (!target || !step || *step != 1)
            return false;
        name = *target;
        return true;
    }

    // `local t = data[i]`
    static bool ElementLoad(const std::shared_ptr<Statement> &statement, const std::string &index, std::string &dataName, std::string &tempName) {
        const auto declaration = NodeCast<VariableDeclarationNode>(statement);
        const auto indexExpression = declaration ? NodeCast<IndexExpressionNode>(declaration->value) : nullptr;
        if (!indexExpression || !indexExpression->right || !Named(indexExpression->right, index))
            return false;
        const auto *array = NameOf(indexExpression->left);
        const auto *temp = declaration ? NameOf(declaration->identifier) : nullptr;
        if (!array || !temp)
            return false;
        dataName = *array;
        tempName = *temp;
        return true;
    }

    static void Substitute(const Statements &statements, const std::string &name, const std::shared_ptr<Expression> &replacement) {
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &slot) {
            if (Named(slot, name)) {
                const_cast<std::shared_ptr<Expression> &>(slot) = CloneExpression(replacement);
                return;
            }
            ForEachSubExpression(slot, visit);
        };
        for (const auto &statement : statements) {
            ForEachStatementExpression(statement, visit);
            ForEachChildBlock(statement, [&](const Statements &nested) { Substitute(nested, name, replacement); });
        }
    }

    static bool ZeroReturnGuard(const std::shared_ptr<Statement> &statement, const std::string &dataName, const std::string &returnName) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->condition || !branch->thenBranch || (branch->elseBranch && !branch->elseBranch->body.empty()) ||
            branch->thenBranch->body.size() != 1)
            return false;
        const auto binary = NodeCast<BinaryExpressionNode>(branch->condition);
        if (!binary || binary->op != "==")
            return false;
        const auto isZero = [](const std::shared_ptr<Expression> &expression) { const auto value = Literal(expression); return value && *value == 0; };
        const auto isLength = [&](const std::shared_ptr<Expression> &expression) {
            const auto unary = NodeCast<UnaryExpressionNode>(expression);
            return unary && unary->op == "#" && Named(unary->operand, dataName);
        };
        if (!((isLength(binary->left) && isZero(binary->right)) || (isLength(binary->right) && isZero(binary->left))))
            return false;
        const auto ret = NodeCast<ReturnStatementNode>(branch->thenBranch->body.front());
        return ret && ret->returnValues.size() == 1 && Named(ret->returnValues.front(), returnName);
    }

    static bool StateAssignment(const std::shared_ptr<Statement> &statement, const std::string &stateName, double &target) {
        const auto assignment = NodeCast<AssignmentStatementNode>(statement);
        if (!assignment || !Named(assignment->left, stateName))
            return false;
        const auto value = Literal(assignment->right);
        if (!value)
            return false;
        target = *value;
        return true;
    }

    static bool StateTruth(const std::shared_ptr<Expression> &condition, std::shared_ptr<Expression> &truthCondition, double &whenTrue,
                           double &whenFalse) {
        if (const auto branch = NodeCast<IfExpressionNode>(condition)) {
            const auto first = Literal(branch->thenExpr), second = Literal(branch->elseExpr);
            if (!branch->condition || !first || !second)
                return false;
            truthCondition = branch->condition;
            whenTrue = *first;
            whenFalse = *second;
            return true;
        }
        const auto binary = NodeCast<BinaryExpressionNode>(condition);
        const auto innerThen = NodeCast<BinaryExpressionNode>(binary && binary->op == "or" ? binary->left : nullptr);
        if (!binary || binary->op != "or" || !innerThen || innerThen->op != "and")
            return false;
        const auto first = Literal(innerThen->right), second = Literal(binary->right);
        if (!first || !second)
            return false;
        truthCondition = innerThen->left;
        whenTrue = *first;
        whenFalse = *second;
        return true;
    }

    struct Toggle {
        std::shared_ptr<Expression> condition;
        double trueState = 0;
        double falseState = 0;
    };

    static std::optional<Toggle> ReadToggle(const std::shared_ptr<Statement> &statement, const std::string &stateName) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->condition || !branch->thenBranch || !branch->elseBranch || branch->thenBranch->body.size() != 1 ||
            branch->elseBranch->body.size() != 1)
            return std::nullopt;
        Toggle out;
        out.condition = branch->condition;
        if (!StateAssignment(branch->thenBranch->body.front(), stateName, out.trueState) ||
            !StateAssignment(branch->elseBranch->body.front(), stateName, out.falseState))
            return std::nullopt;
        return out;
    }

    static bool IsContinueTest(const std::shared_ptr<Expression> &condition, const std::string &indexName, const std::string &dataName) {
        const auto test = NodeCast<BinaryExpressionNode>(condition);
        if (!test || test->op != "~=" || !Named(test->left, indexName))
            return false;
        const auto length = NodeCast<UnaryExpressionNode>(test->right);
        return length && length->op == "#" && Named(length->operand, dataName);
    }

    static bool ToggleExpression(const std::shared_ptr<Statement> &expression, const std::string &stateName, Toggle &inner) {
        if (const auto branch = NodeCast<IfExpressionNode>(expression)) {
            if (!branch->condition)
                return false;
            const auto first = Literal(branch->thenExpr), second = Literal(branch->elseExpr);
            if (!first || !second)
                return false;
            inner = Toggle{branch->condition, *first, *second};
            return true;
        }
        if (const auto assignment = NodeCast<AssignmentStatementNode>(expression); assignment && Named(assignment->left, stateName))
            return StateTruth(assignment->right, inner.condition, inner.trueState, inner.falseState);
        return false;
    }

    // `if i ~= #data then state = <stay or swap> else state = 4 end`
    static bool ReadTransition(const std::shared_ptr<Statement> &statement, const std::string &stateName, const std::string &indexName,
                               const std::string &dataName, Toggle &inner) {
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement); assignment && Named(assignment->left, stateName)) {
            const auto selected = NodeCast<IfExpressionNode>(assignment->right);
            if (!selected || !IsContinueTest(selected->condition, indexName, dataName))
                return false;
            const auto exitState = Literal(selected->elseExpr);
            if (!exitState || *exitState != 4)
                return false;
            if (const auto nested = NodeCast<IfExpressionNode>(selected->thenExpr)) {
                const auto first = Literal(nested->thenExpr), second = Literal(nested->elseExpr);
                if (!nested->condition || !first || !second)
                    return false;
                inner = Toggle{nested->condition, *first, *second};
                return true;
            }
            Toggle toggle;
            if (!StateTruth(selected->thenExpr, toggle.condition, toggle.trueState, toggle.falseState))
                return false;
            inner = std::move(toggle);
            return true;
        }
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->condition || !branch->thenBranch || !branch->elseBranch || branch->thenBranch->body.size() != 1 ||
            branch->elseBranch->body.size() != 1)
            return false;
        if (!IsContinueTest(branch->condition, indexName, dataName))
            return false;
        double exitState = 0;
        if (!StateAssignment(branch->elseBranch->body.front(), stateName, exitState) || exitState != 4)
            return false;
        const auto body = branch->thenBranch->body.front();
        if (const auto nested = NodeCast<IfStatementNode>(body)) {
            if (!nested->condition || !nested->thenBranch || !nested->elseBranch || nested->thenBranch->body.size() != 1 ||
                nested->elseBranch->body.size() != 1)
                return false;
            inner.condition = nested->condition;
            return StateAssignment(nested->thenBranch->body.front(), stateName, inner.trueState) &&
                   StateAssignment(nested->elseBranch->body.front(), stateName, inner.falseState);
        }
        return ToggleExpression(body, stateName, inner);
    }

    static bool ConditionStays(const Toggle &toggle, double keepState, double otherState, std::shared_ptr<Expression> &readyTrue) {
        if (toggle.trueState == keepState && toggle.falseState == otherState) {
            readyTrue = CloneExpression(toggle.condition);
            return true;
        }
        if (toggle.trueState == otherState && toggle.falseState == keepState) {
            readyTrue = Negated(CloneExpression(toggle.condition));
            return true;
        }
        return false;
    }

    struct Arm {
        std::string index;
        std::string data;
        std::string temp;
        std::vector<std::shared_ptr<Statement>> middle;
        Toggle toggle;
    };

    static std::optional<Arm> ReadArm(const std::shared_ptr<BlockStatementNode> &block, const std::string &stateName) {
        if (!block || block->body.size() < 4)
            return std::nullopt;
        Arm arm;
        if (!ToggleIncrement(block->body[0], arm.index) || !ElementLoad(block->body[1], arm.index, arm.data, arm.temp))
            return std::nullopt;
        if (!ReadTransition(block->body.back(), stateName, arm.index, arm.data, arm.toggle))
            return std::nullopt;
        arm.middle.assign(block->body.begin() + 2, block->body.end() - 1);
        return arm;
    }

    bool Rewrite(Statements &statements, size_t index) {
        const auto loop = NodeCast<WhileStatementNode>(statements[index]);
        if (!loop || !loop->condition || !loop->body || loop->body->body.size() != 1)
            return false;
        const auto condition = NodeCast<BinaryExpressionNode>(loop->condition);
        if (!condition || condition->op != "~=")
            return false;
        const auto *stateName = NameOf(condition->left);
        const auto zero = Literal(condition->right);
        if (!stateName || !zero || *zero != 0)
            return false;
        if (index == 0 || index + 1 >= statements.size())
            return false;
        const auto stateDeclaration = NodeCast<VariableDeclarationNode>(statements[index - 1]);
        if (!stateDeclaration || !Named(stateDeclaration->identifier, *stateName)) {
            return false;
        }
        const auto ret = NodeCast<ReturnStatementNode>(statements[index + 1]);
        if (!ret || ret->returnValues.size() != 1) {
            return false;
        }
        const auto *returnName = NameOf(ret->returnValues.front());
        if (!returnName)
            return false;

        // collect the dispatcher chain
        std::vector<std::shared_ptr<IfStatementNode>> chain;
        std::shared_ptr<IfStatementNode> current = NodeCast<IfStatementNode>(loop->body->body.front());
        while (current) {
            chain.push_back(current);
            if (!current->elseBranch || current->elseBranch->body.empty())
                break;
            if (current->elseBranch->body.size() != 1)
                return false;
            current = NodeCast<IfStatementNode>(current->elseBranch->body.front());
        }
        if (chain.size() != 4) {
            return false;
        }
        std::array<std::shared_ptr<BlockStatementNode>, 5> arms{};
        for (const auto &branch : chain) {
            const auto test = NodeCast<BinaryExpressionNode>(branch->condition);
            if (!test || test->op != "==" || !Named(test->left, *stateName))
                return false;
            const auto value = Literal(test->right);
            if (!value || *value < 1 || *value > 4 || arms[static_cast<size_t>(*value)])
                return false;
            if (!branch->thenBranch)
                return false;
            arms[static_cast<size_t>(*value)] = branch->thenBranch;
        }
        if (!arms[1] || !arms[2] || !arms[3] || !arms[4]) {
            return false;
        }

        // state 2: choose the starting arm from a condition
        if (arms[2]->body.size() != 1)
            return false;
        const auto initialAssignment = NodeCast<AssignmentStatementNode>(arms[2]->body.front());
        if (!initialAssignment || !Named(initialAssignment->left, *stateName)) {
            return false;
        }
        std::shared_ptr<Expression> initialCondition;
        double firstState = 0, secondState = 0;
        if (!StateTruth(initialAssignment->right, initialCondition, firstState, secondState)) {
            return false;
        }
        if (!((firstState == 1 && secondState == 3) || (firstState == 3 && secondState == 1)))
            return false;
        const double blueState = firstState, goldState = secondState;

        // state 4: leave the dispatcher
        double exitState = 0;
        if (arms[4]->body.size() != 1 || !StateAssignment(arms[4]->body.front(), *stateName, exitState) || exitState != 0)
            return false;

        auto blue = ReadArm(arms[static_cast<size_t>(blueState)], *stateName);
        auto gold = ReadArm(arms[static_cast<size_t>(goldState)], *stateName);
        if (!blue || !gold || blue->index != gold->index || gold->data != blue->data || blue->middle.empty() || gold->middle.empty())
            return false;

        std::shared_ptr<Expression> stayCondition;
        if (!ConditionStays(blue->toggle, blueState, goldState, stayCondition))
            return false;
        const auto blueDeclaration = NodeCast<VariableDeclarationNode>(arms[static_cast<size_t>(blueState)]->body[1]);
        if (!blueDeclaration)
            return false;
        Substitute(gold->middle, gold->temp, blueDeclaration->identifier);
        // build the shared index step and the arm test
        const auto indexIdentifier = [&]() -> std::shared_ptr<Expression> {
            const auto declaration = NodeCast<VariableDeclarationNode>(statements[index - 2]);
            if (declaration && Named(declaration->identifier, blue->index))
                return CloneExpression(declaration->identifier);
            return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(blue->index));
        }();
        const auto dataExpression = [&]() -> std::shared_ptr<Expression> {
            for (const auto &statement : statements) {
                if (const auto declaration = NodeCast<VariableDeclarationNode>(statement); declaration && Named(declaration->identifier, blue->data))
                    return CloneExpression(declaration->identifier);
            }
            return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(blue->data));
        }();
        const auto stateIdentifier = CloneExpression(stateDeclaration->identifier);
        const auto flagTest = Fission::MakeShared<IfStatementNode>();
        flagTest->condition = CloneExpression(stateIdentifier);
        flagTest->thenBranch = Fission::MakeShared<BlockStatementNode>();
        flagTest->thenBranch->body = std::move(blue->middle);
        flagTest->elseBranch = Fission::MakeShared<BlockStatementNode>();
        flagTest->elseBranch->body = std::move(gold->middle);

        const auto toggle = Fission::MakeShared<IfStatementNode>();
        toggle->condition = Negated(std::move(stayCondition));
        toggle->thenBranch = Fission::MakeShared<BlockStatementNode>();
        toggle->thenBranch->body.push_back(Fission::MakeShared<AssignmentStatementNode>(
            CloneExpression(stateIdentifier), Fission::MakeShared<UnaryExpressionNode>("not ", CloneExpression(stateIdentifier))
        ));

        auto body = Fission::MakeShared<BlockStatementNode>();
        body->body.push_back(arms[static_cast<size_t>(blueState)]->body[0]);
        body->body.push_back(arms[static_cast<size_t>(blueState)]->body[1]);
        body->body.push_back(flagTest);
        body->body.push_back(toggle);
        loop->condition = Fission::MakeShared<BinaryExpressionNode>(
            "<", std::move(indexIdentifier), Fission::MakeShared<UnaryExpressionNode>("#", std::move(dataExpression))
        );
        loop->body = std::move(body);

        stateDeclaration->value = std::move(initialCondition);
        stateDeclaration->type.reset();
        stateDeclaration->bConst = false;

        // the loop condition now handles an empty table
        for (size_t guard = index; guard-- > 0 && guard + 4 >= index;) {
            if (!ZeroReturnGuard(statements[guard], blue->data, *returnName))
                continue;
            statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(guard));
            return true;
        }
        return true;
    }

    void WalkExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto closure = NodeCast<FunctionDeclarationNode>(expression); closure && closure->lpFunctionBody) {
            Walk(closure->lpFunctionBody->body);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }

    void Walk(Statements &statements) {
        for (size_t index = 0; index < statements.size(); ++index) {
            Fission::CheckDecompileDeadline();
            const auto statement = statements[index];
            if (!statement)
                continue;
            if (const auto closure = NodeCast<FunctionDeclarationNode>(statement); closure && closure->lpFunctionBody)
                Walk(closure->lpFunctionBody->body);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { WalkExpression(slot); });
            ForEachChildBlock(statement, [&](Statements &nested) { Walk(nested); });
            if (Rewrite(statements, index) && index > 0)
                --index;
        }
    }
};
