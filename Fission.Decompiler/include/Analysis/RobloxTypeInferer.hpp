#pragma once

#include "ASTLifter.hpp"
#include "Rewriters/ShadowRenamer.hpp"

#include <optional>
#include <string>

class RobloxTypeInferer {
  public:
    // what `library.methodName(...)` returns, when the library fixes it
    static std::optional<std::string> LibraryFunctionType(const std::string &library, const std::string &methodName);
    // Annotates locals with the types engine and library calls give them, and names locals after the child, class or service they look up
    // unless the debug info names them.
    void Infer(ASTFunction &ast, bool inferTypes, bool autoNameVariables, const RecordedNameRestorer &recorded);
};
