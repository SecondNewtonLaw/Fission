//
// Created by Dottik on 21/12/2026.
//

#pragma once

#include <Luau/Common.h>

#include <cstring>
#include <utility>
#include <vector>

// Turns Luau's user-defined-class bytecode format on or off until the end of the scope; the flags are process-wide.
class ScopedClassFormat {
  public:
    explicit ScopedClassFormat(bool enabled) {
        for (auto *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
            if (std::strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 || std::strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0)
                m_saved.emplace_back(flag, std::exchange(flag->value, enabled));
    }
    ~ScopedClassFormat() {
        for (const auto &[flag, value] : m_saved)
            flag->value = value;
    }
    ScopedClassFormat(const ScopedClassFormat &) = delete;
    ScopedClassFormat &operator=(const ScopedClassFormat &) = delete;

  private:
    std::vector<std::pair<Luau::FValue<bool> *, bool>> m_saved;
};
