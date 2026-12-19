#pragma once

#include "Fission/Types.hpp"

#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace Fission {

enum class BindingKind {
    Parameter,
    Local,
    LoopVariable,
    Upvalue,
    Global,
};

struct RenameHint {
    std::string_view callee;
    std::string_view suggestedName;
    std::string_view parameter;
    std::size_t argumentIndex = 0;
    bool isResult = false;
};

struct BindingInfo {
    BindingKind kind = BindingKind::Local;
    std::string_view currentName;
    std::string_view suggestedName;
    std::string_view inferredType;
    std::string_view enclosingFunction;
    std::size_t readCount = 0;
    std::size_t writeCount = 0;
    std::size_t scopeDepth = 0;
    bool captured = false;
    bool immutable = false;
    bool exported = false;
    std::span<const RenameHint> hints{};
};

struct RenameSignature {
    // Qualified call/declaration name. Use ":Method" to match any method receiver,
    // "*.member" to match any table member, or an exact path such as "string.format".
    std::string callee;
    // Positional names for call arguments and function parameters.
    std::vector<std::string> parameters;
    // Suggested name for a local assigned the call result.
    std::optional<std::string> result;
};

class RenameExtension {
  public:
    virtual ~RenameExtension() = default;

    // Optional signature table bundled with the extension.
    virtual std::span<const RenameSignature> Signatures() const { return {}; }

    // Return nullopt to defer to signature hints, or currentName to block renaming.
    virtual std::optional<std::string> SuggestName(const BindingInfo& binding) const {
        (void)binding;
        return std::nullopt;
    }
};

struct RenameOptions {
    bool renameParameters = true;
    bool renameLocals = true;
    bool renameLoopVariables = true;
    bool renameUpvalues = true;
    bool renameGlobals = false;
    bool preserveLeadingUnderscore = true;
    bool preserveExportedNames = true;
    std::vector<RenameSignature> signatures;
    std::shared_ptr<const RenameExtension> extension;
};

struct RenameResult {
    std::string source;
    std::size_t renamedBindings = 0;
    std::vector<Diagnostic> diagnostics;
};

Result<RenameResult> RenameSource(std::string_view source, const RenameOptions& options = {});

}
