#include "Fission/Fission.hpp"

#include "../Decompiler/IntegrationTestSupport.hpp"

#include <catch2/catch_test_macros.hpp>
#include <memory>
#include <string>
#include <vector>

namespace {

std::string BytecodeText(const Fission::Compilation &compilation) {
    return std::string(reinterpret_cast<const char *>(compilation.bytecode.data()), compilation.bytecode.size());
}

void RewriteNumberStatement(const std::shared_ptr<Statement> &statement);

void RewriteNumberExpression(const std::shared_ptr<Expression> &expression) {
    if (!expression)
        return;
    if (const auto integer = NodeCast<IntegerLiteralNode>(expression)) {
        if (integer->value == 1)
            integer->value = 2;
        return;
    }
    if (const auto number = NodeCast<NumberLiteralNode>(expression)) {
        if (number->value == 1.0)
            number->value = 2.0;
        return;
    }
    if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
        if (function->lpFunctionBody)
            for (const auto &statement : function->lpFunctionBody->body)
                RewriteNumberStatement(statement);
        return;
    }
    ForEachSubExpression(expression, [](const std::shared_ptr<Expression> &child) { RewriteNumberExpression(child); });
}

void RewriteNumberStatement(const std::shared_ptr<Statement> &statement) {
    if (!statement)
        return;
    ForEachStatementExpression(statement, [](const std::shared_ptr<Expression> &expression) { RewriteNumberExpression(expression); });
    ForEachChildBlock(statement, [](const std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &child : body)
            RewriteNumberStatement(child);
    });
    if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
        for (const auto &child : function->lpFunctionBody->body)
            RewriteNumberStatement(child);
}

class ReplaceOneWithTwo final : public Fission::RewriterExtension {
  public:
    ReplaceOneWithTwo(bool robloxOnly, int &calls)
        : m_robloxOnly(robloxOnly), m_calls(calls) {}

    std::string_view Name() const override { return "Replace One With Two"; }
    Fission::RewriterPhase Phase() const override { return Fission::RewriterPhase::Final; }
    bool RobloxOnly() const override { return m_robloxOnly; }
    void Rewrite(std::vector<std::shared_ptr<Statement>> &statements) const override {
        ++m_calls;
        for (const auto &statement : statements)
            RewriteNumberStatement(statement);
    }

  private:
    bool m_robloxOnly;
    int &m_calls;
};

class PrefixRename final : public Fission::RenameExtension {
  public:
    std::span<const Fission::RenameSignature> Signatures() const override {
        static const std::vector<Fission::RenameSignature> signatures = {
            {"multiply", {"leftFactor", "rightFactor"}, std::nullopt},
        };
        return signatures;
    }

    std::optional<std::string> SuggestName(const Fission::BindingInfo &binding) const override {
        if (binding.currentName == "a")
            return "alpha";
        if (binding.currentName == "b")
            return "beta";
        if (binding.currentName == "value")
            return "factor";
        return std::nullopt;
    }
};

} // namespace

TEST_CASE("Public API: compile, decompile, and optimize source", "[API][Integration]") {
    const std::string source = R"LUA(local total = 0
for index = 1, 4 do
    if index % 2 == 0 then
        total += index
    end
end
print(total))LUA";
    auto compiled = Fission::CompileSource(source);
    REQUIRE(compiled.has_value());
    auto module = Fission::Decompile(compiled->bytecode);
    REQUIRE(module.has_value());
    integration_test::CheckOutput(BytecodeText(*compiled), module->source, Luau::CompileOptions{1, 2});
    auto optimized = Fission::OptimizeSource(source);
    REQUIRE(optimized.has_value());
    integration_test::CheckOutput(BytecodeText(*compiled), optimized->source, Luau::CompileOptions{1, 2});
}

TEST_CASE("Public API: signatures rename parameters, call arguments, and results", "[API][Rename][Integration]") {
    const std::string source = R"LUA(local function f(a, b)
    local r = math.max(a, b)
    return r
end
local left = 3
local right = 7
print(f(left, right)))LUA";
    Fission::RenameOptions options;
    options.signatures = {
        {"f", {"cmd", "args"}, std::nullopt},
        {"math.max", {"firstValue", "secondValue"}, std::optional<std::string>("maximum")},
    };
    auto renamed = Fission::RenameSource(source, options);
    REQUIRE(renamed.has_value());
    REQUIRE(renamed->renamedBindings > 0);
    CHECK(renamed->source.find("cmd") != std::string::npos);
    CHECK(renamed->source.find("args") != std::string::npos);
    CHECK(renamed->source.find("maximum") != std::string::npos);
    integration_test::CheckSource(source, renamed->source, Luau::CompileOptions{1, 2});

    Fission::DecompileOptions decompileOptions;
    decompileOptions.rename = options;
    auto module = Fission::DecompileSource(source, decompileOptions);
    REQUIRE(module.has_value());
    CHECK(module->source.find("cmd") != std::string::npos);
    CHECK(module->source.find("args") != std::string::npos);
    integration_test::CheckSource(source, module->source, Luau::CompileOptions{1, 2});
}

TEST_CASE("Public API: rename extension handles anonymous parameters and call-site hints", "[API][Rename][Integration]") {
    const std::string source = R"LUA(local function combine(a, b)
    return a + b
end
local scale = function(value)
    return value * 2
end
local function multiply(m, n)
    return m * n
end
print(combine(1, 2), scale(3), multiply(4, 5)))LUA";
    Fission::RenameOptions options;
    options.signatures = {{"combine", {"first", "second"}, std::nullopt}};
    options.extension = std::make_shared<PrefixRename>();
    auto renamed = Fission::RenameSource(source, options);
    if (!renamed) {
        std::string details = renamed.error().message;
        for (const auto &diagnostic : renamed.error().diagnostics)
            details += " | " + diagnostic.message;
        FAIL(details);
    }
    CHECK(renamed->source.find("alpha") != std::string::npos);
    CHECK(renamed->source.find("beta") != std::string::npos);
    CHECK(renamed->source.find("factor") != std::string::npos);
    CHECK(renamed->source.find("leftFactor") != std::string::npos);
    CHECK(renamed->source.find("rightFactor") != std::string::npos);
    integration_test::CheckSource(source, renamed->source, Luau::CompileOptions{1, 2});
}

TEST_CASE("Public API: rewriter extensions honor phase and preset", "[API][Rewriter][Integration]") {
    const std::string source = "print(1)";
    int defaultCalls = 0;
    Fission::DecompileOptions defaultOptions;
    defaultOptions.rewriters.preset = Fission::RewriterPreset::Default;
    defaultOptions.rewriters.extensions.push_back(std::make_shared<ReplaceOneWithTwo>(false, defaultCalls));
    auto defaultResult = Fission::DecompileSource(source, defaultOptions);
    REQUIRE(defaultResult.has_value());
    CHECK(defaultCalls == 1);
    integration_test::CheckSource("print(2)", defaultResult->source, Luau::CompileOptions{1, 2});

    int robloxOnlyCalls = 0;
    Fission::DecompileOptions plainOptions;
    plainOptions.rewriters.preset = Fission::RewriterPreset::Default;
    plainOptions.rewriters.extensions.push_back(std::make_shared<ReplaceOneWithTwo>(true, robloxOnlyCalls));
    auto plainResult = Fission::DecompileSource(source, plainOptions);
    REQUIRE(plainResult.has_value());
    CHECK(robloxOnlyCalls == 0);

    Fission::DecompileOptions robloxOptions;
    robloxOptions.rewriters.preset = Fission::RewriterPreset::Roblox;
    robloxOptions.rewriters.extensions.push_back(std::make_shared<ReplaceOneWithTwo>(true, robloxOnlyCalls));
    auto robloxResult = Fission::DecompileSource(source, robloxOptions);
    REQUIRE(robloxResult.has_value());
    CHECK(robloxOnlyCalls == 1);
    integration_test::CheckSource("print(2)", robloxResult->source, Luau::CompileOptions{1, 2});
}
