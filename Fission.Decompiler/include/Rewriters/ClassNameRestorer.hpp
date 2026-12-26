//
// Created by Dottik on 25/12/2026.
//

// Gives each class the name its bytecode records. Where the hidden variable of that name is read past the class, it gets an alias first:
// `const BaseEntry = Entry` ahead of `local class Entry extends BaseEntry`.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/DeadCodeSupport.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class ClassNameRestorer {
  public:
    using Body = std::vector<std::shared_ptr<Statement>>;

    static void Run(Fission::ScopeMap &map, Body &root) {
        for (bool aliased = true; aliased;) {
            aliased = false;
            for (uint32_t binding = 0; binding < map.Bindings().size() && !aliased; ++binding) {
                auto *declaration = ClassOf(map, binding);
                if (!declaration || declaration->declaredName.empty() || declaration->declaredName == declaration->className ||
                    map.Rename(binding, declaration->declaredName, true))
                    continue;
                aliased = AliasHidden(map, binding, *declaration, root);
                if (aliased)
                    continue;
                for (int number = 2; !map.Rename(binding, declaration->declaredName + "_" + std::to_string(number)) && number < 1000;)
                    ++number;
                declaration->declaredName = declaration->className;
            }
            if (aliased)
                map = Fission::ScopeMap{root};
        }
    }

  private:
    static ClassDeclarationNode *ClassOf(const Fission::ScopeMap &map, uint32_t binding) {
        const auto &variable = map.Bindings()[binding];
        auto *node = variable.kind == Fission::ScopeMap::BindingKind::Class ? map.Occurrences()[variable.occurrences.front()].node : nullptr;
        return node && node->nodeKind == ASTNodeKind::ClassDeclaration ? static_cast<ClassDeclarationNode *>(node) : nullptr;
    }

    static bool AliasHidden(const Fission::ScopeMap &map, uint32_t binding, ClassDeclarationNode &declaration, Body &root) {
        constexpr uint32_t kNone = Fission::ScopeMap::kNone;
        const auto &variable = map.Bindings()[binding];
        const std::string &name = declaration.declaredName;
        uint32_t hidden = kNone;
        std::vector<IdentifierExpressionNode *> reads;
        for (const auto &occurrence : map.Occurrences()) {
            const bool inherits = occurrence.node && occurrence.node == declaration.superclass.get();
            if ((!inherits && (occurrence.at < variable.begin || variable.end <= occurrence.at)) || map.NameOf(occurrence) != name)
                continue;
            if (occurrence.binding == kNone || variable.begin <= map.Bindings()[occurrence.binding].begin)
                return false;
            const auto &other = map.Bindings()[occurrence.binding];
            if ((hidden != kNone && hidden != occurrence.binding) || other.writes > 0 || other.uncertain || !other.initialized || !occurrence.node ||
                occurrence.node->nodeKind != ASTNodeKind::IdentifierExpression)
                return false;
            hidden = occurrence.binding;
            reads.push_back(static_cast<IdentifierExpressionNode *>(occurrence.node));
        }
        if (hidden == kNone)
            return false;
        Body *around = nullptr;
        size_t place = 0;
        auto find = [&](Body &body) {
            for (size_t at = 0; at < body.size(); ++at)
                if (body[at].get() == &declaration) {
                    around = &body;
                    place = at;
                }
        };
        Fission::VisitEveryBlock(root, find);
        if (!around)
            return false;

        std::string alias;
        // a copy made right ahead of the class serves
        if (const auto *copy = place > 0 ? NodeAs<VariableDeclarationNode>((*around)[place - 1]) : nullptr;
            copy && copy->bConst && copy->extraIdentifiers.empty() && copy->value)
            if (const auto *read = map.Find(copy->value.get()); read && read->binding == hidden)
                if (const auto *target = NodeAs<IdentifierExpressionNode>(copy->identifier))
                    alias = target->identifier->name;
        if (alias.empty()) {
            const std::string base = (map.Find(declaration.superclass.get()) && map.Find(declaration.superclass.get())->binding == hidden ? "Base" : "Outer") + name;
            const Fission::ScopeMap::Span region{0, map.Functions().front().end};
            alias = base;
            for (int number = 2; map.Spells(alias, region); ++number)
                alias = base + "_" + std::to_string(number);
            auto copy = Fission::MakeShared<VariableDeclarationNode>(
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(alias)),
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name))
            );
            copy->bConst = true;
            around->insert(around->begin() + static_cast<std::ptrdiff_t>(place), std::move(copy));
        }
        const auto spelled = Fission::MakeShared<Identifier>(alias);
        for (auto *read : reads)
            read->identifier = spelled;
        for (const auto &function : map.Functions())
            if (function.node && variable.begin < function.end && function.begin < variable.end && function.node->capturedNames.contains(name))
                function.node->capturedNames.insert(alias);
        return true;
    }
};
