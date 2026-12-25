//
// Created by Dottik on 24/12/2026.
//

#pragma once

#include "ASTLifter.hpp"

// Annotates parameters and locals with the type every value the program shows them holding has. A type the program contradicts
// anywhere is left out: a missing annotation costs nothing, a wrong one misleads.
class TypeInferer {
  public:
    // `sourceTyped`: the bytecode carries the types the source wrote, so a parameter without one takes only what the language requires of it.
    static void Infer(ASTFunction &ast, bool sourceTyped);
};
