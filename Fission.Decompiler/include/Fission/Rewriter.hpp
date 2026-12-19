#pragma once

#include "Fission/Types.hpp"

#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"

#include <memory>
#include <string_view>
#include <vector>

namespace Fission {

enum class RewriterPreset {
    // Core Luau pipeline; Roblox naming still activates when Roblox globals are present.
    Default,
    // Core pipeline tuned for Roblox programs.
    Roblox,
};

enum class RewriterPhase {
    BeforeNaming,
    AfterNaming,
    Final,
};

class RewriterExtension {
  public:
    virtual ~RewriterExtension() = default;
    virtual std::string_view Name() const = 0;
    virtual RewriterPhase Phase() const { return RewriterPhase::AfterNaming; }
    virtual bool RobloxOnly() const { return false; }
    virtual void Rewrite(std::vector<std::shared_ptr<Statement>> &statements) const = 0;
};

struct RewriterOptions {
    RewriterPreset preset = RewriterPreset::Default;
    std::vector<std::shared_ptr<const RewriterExtension>> extensions;
};

}
