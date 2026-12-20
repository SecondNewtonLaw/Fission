#pragma once

#include "ASTLifter.hpp"

#include <memory>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

class RobloxTypeInferer : public Visitor {
  public:
    // what `library.methodName(...)` returns, when the library fixes it
    static std::optional<std::string> LibraryFunctionType(const std::string &library, const std::string &methodName);
    void Infer(ASTFunction &ast, bool inferTypes = true, bool autoNameVariables = false);

    void Visit(IntegerLiteralNode *lpNode) override;
    void Visit(RootNode *lpNode) override;
    void Visit(Identifier *lpNode) override;
    void Visit(FunctionDeclarationNode *lpNode) override;
    void Visit(CommentNode *lpNode) override;
    void Visit(CallExpressionNode *lpNode) override;
    void Visit(UnaryExpressionNode *lpNode) override;
    void Visit(IndexExpressionNode *lpNode) override;
    void Visit(MemberExpressionNode *lpNode) override;
    void Visit(ReturnStatementNode *lpNode) override;
    void Visit(ExpressionStatementNode *lpNode) override;
    void Visit(BreakStatementNode *lpNode) override;
    void Visit(ContinueStatementNode *lpNode) override;
    void Visit(BlockStatementNode *lpNode) override;
    void Visit(WhileStatementNode *lpNode) override;
    void Visit(IfStatementNode *lpNode) override;
    void Visit(AssignmentStatementNode *lpNode) override;
    void Visit(TableBinaryExpressionNode *lpNode) override;
    void Visit(BinaryExpressionNode *lpNode) override;
    void Visit(IfExpressionNode *lpNode) override;
    void Visit(StringLiteralNode *lpNode) override;
    void Visit(NumberLiteralNode *lpNode) override;
    void Visit(BooleanLiteralNode *lpNode) override;
    void Visit(IdentifierExpressionNode *lpNode) override;
    void Visit(VariableDeclarationNode *lpNode) override;
    void Visit(NilLiteralNode *lpNode) override;
    void Visit(TableLiteralNode *lpNode) override;
    void Visit(NoExpressionNode *lpNode) override;
    void Visit(NameCallExpressionNode *lpNode) override;
    void Visit(ForNumericNode *lpNode) override;
    void Visit(ForGeneralNode *lpNode) override;
    void Visit(CompoundBinaryExpressionNode *lpNode) override;
    void Visit(RepeatStatementNode *lpNode) override;
    void Visit(VarArgExpression *lpNode) override;
    void Visit(FunctionArgumentExpression *lpNode) override;
    void Visit(VectorNode *lpNode) override;
    void Visit(ClassDeclarationNode *lpNode) override;

  private:
    // names to strings for the scope being visited; a statement list rolls back what it set when it ends
    class ScopedNames {
      public:
        bool contains(const std::string &key) const { return m_values.contains(key); }
        const std::string &at(const std::string &key) const { return m_values.at(key); }
        void Set(const std::string &key, std::string value) {
            Journal(key);
            m_values.insert_or_assign(key, std::move(value));
        }
        void Erase(const std::string &key) {
            if (!contains(key))
                return;
            Journal(key);
            m_values.erase(key);
        }
        size_t Mark() const { return m_journal.size(); }
        void Rollback(size_t mark) {
            for (; m_journal.size() > mark; m_journal.pop_back()) {
                auto &[key, old] = m_journal.back();
                if (old)
                    m_values.insert_or_assign(key, std::move(*old));
                else
                    m_values.erase(key);
            }
        }

      private:
        void Journal(const std::string &key) {
            const auto it = m_values.find(key);
            m_journal.emplace_back(key, it == m_values.end() ? std::nullopt : std::optional{it->second});
        }
        std::unordered_map<std::string, std::string> m_values;
        std::vector<std::pair<std::string, std::optional<std::string>>> m_journal;
    };
    using TypeEnv = ScopedNames;

    TypeEnv m_env;
    ScopedNames m_renames;
    std::set<std::string> m_names;
    std::set<std::string> m_autoNames;
    int32_t m_autoNameCounter = 0;
    bool m_inferTypes = true;
    bool m_autoNameVariables = false;

    static std::shared_ptr<Expression> MakeTypeAnnotation(const std::string &typeName);
    static std::optional<std::string> IdentifierName(const std::shared_ptr<Expression> &expr);
    static std::optional<std::string> StringLiteralValue(const std::shared_ptr<Expression> &expr);
    static std::optional<std::string> MemberKeyName(const std::shared_ptr<Expression> &expr);
    static std::optional<std::string> ClassArgument(const std::vector<std::shared_ptr<Expression>> &args, size_t index);
    static std::optional<std::string> CallReturnType(const std::string &methodName, const std::vector<std::shared_ptr<Expression>> &args, size_t classArgIndex);
    static std::optional<std::string> CallAutoName(const std::string &methodName, const std::vector<std::shared_ptr<Expression>> &args, size_t classArgIndex);
    static std::string SanitizeIdentifier(std::string name);
    static void AnnotateCallReturn(CallExpressionNode *call, const std::optional<std::string> &type, TypeEnv &env);
    static void AnnotateCallReturn(NameCallExpressionNode *call, const std::optional<std::string> &type, TypeEnv &env);

    static std::optional<std::string> GlobalFunctionType(const std::string &name, const std::vector<std::shared_ptr<Expression>> &args);
    static std::optional<std::string> LibraryReceiverMethodType(const std::string &receiverType, const std::string &methodName);
    static std::optional<std::string> LiteralType(const std::shared_ptr<Expression> &expr);

    std::optional<std::string> ExpressionType(const std::shared_ptr<Expression> &expr, const TypeEnv &env);
    std::optional<std::string> ExpressionAutoName(const std::shared_ptr<Expression> &expr);
    std::string ResolveAutoName(const std::string &currentName, const std::string &wantedName);
    void RenameIdentifier(const std::shared_ptr<Expression> &expr, const std::string &name);
    void RegisterExistingNames(const std::vector<std::shared_ptr<Statement>> &stmts);
    void VisitNode(const std::shared_ptr<ASTNode> &node);
    void VisitStatementList(const std::vector<std::shared_ptr<Statement>> &stmts);
};
