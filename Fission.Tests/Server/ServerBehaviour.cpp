// Exercise routing, validation, decompilation, captures, and status mapping without socket I/O.

#include "../Decompiler/IntegrationTestSupport.hpp"
#include "FissionVersion.hpp"
#include "Server.hpp"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wlanguage-extension-token"
#pragma clang diagnostic ignored "-Wgnu-anonymous-struct"
#include <boost/json.hpp>
#pragma clang diagnostic pop

#include "Luau/Common.h"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-parameter"
#include "Luau/Compiler.h"
#pragma clang diagnostic pop

#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <chrono>
#include <cstring>
#include <filesystem>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>

namespace {
    void EnableLuauFFlagsOnce() {
        static bool enabled = false;
        if (enabled)
            return;
        enabled = true;
        for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
            if (std::strncmp(flag->name, "Luau", 4) == 0)
                flag->value = true;
    }

    std::string Base64Encode(const std::string &in) {
        static const char *t = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        std::string out;
        unsigned int val = 0;
        int bits = -6;
        for (unsigned char c : in) {
            val = (val << 8) + c;
            bits += 8;
            while (bits >= 0) {
                out.push_back(t[(val >> bits) & 0x3F]);
                bits -= 6;
            }
        }
        if (bits > -6)
            out.push_back(t[((val << 8) >> (bits + 8)) & 0x3F]);
        while (out.size() % 4)
            out.push_back('=');
        return out;
    }

    // Compile a Luau snippet to vanilla bytecode (the wire format the server's "vanilla" mode expects).
    std::string CompileVanilla(const std::string &source) {
        EnableLuauFFlagsOnce();
        Luau::CompileOptions opts{};
        opts.optimizationLevel = 1;
        opts.debugLevel = 2;
        return Luau::compile(source, opts);
    }

    // Route+handle one request with the default config, silencing the decompiler's stdout echo so a
    // successful decompile does not spam the test log.
    Fission::Server::HttpResult Handle(const char *method, const char *target, const std::string &body) {
        Fission::Server::ServerConfig config{};
        std::ostringstream sink;
        std::streambuf *coutBuf = std::cout.rdbuf(sink.rdbuf());
        auto result = Fission::Server::HandleRequest(method, target, body, config);
        std::cout.rdbuf(coutBuf);
        return result;
    }

    bool Contains(const std::string &haystack, const std::string &needle) { return haystack.find(needle) != std::string::npos; }

    // a valid /decompile body for `vanilla` mode wrapping the given base64 bytecode plus optional extra fields.
    std::string DecompileBody(const std::string &b64, const std::string &extraFields = "") {
        return "{\"mode\":\"vanilla\",\"bytecode\":\"" + b64 + "\"" + extraFields + "}";
    }

    // a representative snippet exercising a function, a branch and a return.
    const char *kSnippet = "local function add(a, b)\n"
                           "    if a > b then\n"
                           "        return a + b\n"
                           "    end\n"
                           "    return b\n"
                           "end\n"
                           "print(add(1, 2), add(4, 3), 'quoted \\\"text\\\"')\n"
                           "return add(1, 2)\n";

    void
    CheckResponse(const Fission::Server::HttpResult &response, const std::string &bytecode, const Luau::CompileOptions &options = Luau::CompileOptions{1, 2}) {
        INFO(response.body);
        REQUIRE(response.status == 200);
        REQUIRE(response.contentType == "application/json");
        const auto json = boost::json::parse(response.body);
        REQUIRE(json.at("ok").as_bool());
        const auto &result = json.at("result");
        REQUIRE(result.at("resultCode").as_string() == "Success");
        const auto &source = result.at("decompilationOutput").as_string();
        integration_test::CheckOutput(bytecode, std::string(source.data(), source.size()), options);
    }
} // namespace

// Routing

TEST_CASE("Server: GET / returns the service descriptor", "[Server][Routing]") {
    const auto res = Handle("GET", "/", "");
    CHECK(res.status == 200);
    CHECK(res.contentType == "application/json");
    CHECK(Contains(res.body, "Fission.Server"));
    CHECK(Contains(res.body, "decompile"));
}

TEST_CASE("Server: GET / reports the configured build version", "[Server][Routing]") {
    const auto res = Handle("GET", "/", "");
    REQUIRE(res.status == 200);
    const auto json = boost::json::parse(res.body);
    const auto &version = json.at("version").as_string();
    CHECK(std::string(version.data(), version.size()) == FISSION_VERSION);
}

TEST_CASE("Server: GET /health reports healthy", "[Server][Routing]") {
    const auto res = Handle("GET", "/health", "");
    CHECK(res.status == 200);
    CHECK(Contains(res.body, "\"ok\":true"));
    CHECK(Contains(res.body, "healthy"));
    const auto json = boost::json::parse(res.body);
    // The reported budget is the default 2 GiB, and the resident probe is wired in.
    CHECK(json.at("memoryBudgetBytes").as_int64() == 2ll * 1024 * 1024 * 1024);
    CHECK(json.as_object().contains("residentBytes"));
}

TEST_CASE("Server: an unknown route is 404", "[Server][Routing]") {
    const auto res = Handle("GET", "/does-not-exist", "");
    CHECK(res.status == 404);
    CHECK(Contains(res.body, "Not found"));
}

TEST_CASE("Server: a known path with the wrong method is 404", "[Server][Routing]") {
    // /decompile is POST-only; a GET must not be routed to the decompile handler.
    const auto res = Handle("GET", "/decompile", "");
    CHECK(res.status == 404);
}

// Request validation

TEST_CASE("Server: malformed JSON body is rejected", "[Server][Validation]") {
    const auto res = Handle("POST", "/decompile", "this is not json");
    CHECK(res.status == 400);
    CHECK(Contains(res.body, "Invalid JSON"));
}

TEST_CASE("Server: a non-object JSON body is rejected", "[Server][Validation]") {
    const auto res = Handle("POST", "/decompile", "123");
    CHECK(res.status == 400);
}

TEST_CASE("Server: missing 'mode' is rejected", "[Server][Validation]") {
    const auto res = Handle("POST", "/decompile", "{\"bytecode\":\"AAAA\"}");
    CHECK(res.status == 400);
    CHECK(Contains(res.body, "mode"));
}

TEST_CASE("Server: an unsupported mode is rejected", "[Server][Validation]") {
    const auto res = Handle("POST", "/decompile", "{\"mode\":\"banana\",\"bytecode\":\"AAAA\"}");
    CHECK(res.status == 400);
    CHECK(Contains(res.body, "Invalid mode"));
}

TEST_CASE("Server: missing 'bytecode' is rejected", "[Server][Validation]") {
    const auto res = Handle("POST", "/decompile", "{\"mode\":\"vanilla\"}");
    CHECK(res.status == 400);
    CHECK(Contains(res.body, "bytecode"));
}

TEST_CASE("Server: invalid base64 bytecode is rejected", "[Server][Validation]") {
    const auto res = Handle("POST", "/decompile", "{\"mode\":\"vanilla\",\"bytecode\":\"@@@@not-base64\"}");
    CHECK(res.status == 400);
    CHECK(Contains(res.body, "base64"));
}

// Decompilation

TEST_CASE("Server: valid vanilla bytecode decompiles successfully", "[Server][Decompile][Integration]") {
    EnableLuauFFlagsOnce();
    for (int optimization : {0, 1, 2}) {
        for (int debug : {0, 2}) {
            const Luau::CompileOptions options{optimization, debug};
            const auto bytecode = Luau::compile(kSnippet, options);
            const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode)));
            CheckResponse(res, bytecode, options);
            const auto result = boost::json::parse(res.body).at("result").as_object();
            CHECK(result.contains("irOutput"));
            CHECK(result.contains("timingStatistics"));
            CHECK_FALSE(result.contains("cfg"));
            CHECK_FALSE(result.contains("ast"));
            CHECK_FALSE(result.contains("debugNotes"));
        }
    }
}

TEST_CASE("Server: type inference is enabled by default", "[Server][Decompile][Integration]") {
    const char *source = "local function add(a, b)\n"
                         "    if a > b then\n"
                         "        return a + b\n"
                         "    end\n"
                         "    return b\n"
                         "end\n"
                         "print(add(1, 2), add(4, 3))\n";
    const auto bytecode = CompileVanilla(source);
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode)));
    CheckResponse(res, bytecode);
    CHECK(Contains(res.body, "a: number"));
    CHECK(Contains(res.body, "b: number"));
    const auto flagged = Handle(
        "POST", "/decompile",
        DecompileBody(Base64Encode(bytecode), ",\"flags\":{\"omitFissionComments\":true,\"autoNameVariables\":true}")
    );
    CheckResponse(flagged, bytecode);
    CHECK(Contains(flagged.body, "a: number"));
    CHECK(Contains(flagged.body, "b: number"));
}

// A remote client must not be able to make the server touch its filesystem: the flags that write
// ir_out.txt / cfg.dot (WriteIRToFile / GenerateIRGraph / GenerateSSAIRGraph) and the stdout-noise
// flags are stripped server-side. Requesting writeIRToFile must still decompile but leave no file.
TEST_CASE("Server: filesystem-writing flags are stripped from a request", "[Server][Decompile][Security][Integration]") {
    namespace fs = std::filesystem;
    const fs::path irFile = fs::current_path() / "ir_out.txt";
    std::error_code rmec;
    fs::remove(irFile, rmec); // clear any stale artifact first

    const auto bytecode = CompileVanilla(kSnippet);
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode), ",\"flags\":{\"writeIRToFile\":true,\"generateIRGraph\":true}"));
    CheckResponse(res, bytecode);
    // the write flag was masked, so no ir_out.txt should have appeared in the server's CWD.
    CHECK_FALSE(fs::exists(irFile));
    fs::remove(irFile, rmec);
}

// A missing or non-positive timeout must reset the (thread_local, reused) decompiler budget to the
// server default rather than inherit a prior request's larger budget. Both are accepted and succeed.
TEST_CASE("Server: an invalid or absent timeout still decompiles under the default budget", "[Server][Decompile][Integration]") {
    const auto bytecode = CompileVanilla(kSnippet);
    const std::string b64 = Base64Encode(bytecode);
    const auto neg = Handle("POST", "/decompile", DecompileBody(b64, ",\"timeout\":-5"));
    CheckResponse(neg, bytecode);
    const auto absent = Handle("POST", "/decompile", DecompileBody(b64));
    CheckResponse(absent, bytecode);
}

TEST_CASE("Server: outputs=[cfg,ast] add the CFG graph and AST tree", "[Server][Decompile][Outputs][Integration]") {
    const auto bytecode = CompileVanilla(kSnippet);
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode), ",\"outputs\":[\"cfg\",\"ast\"]"));
    CheckResponse(res, bytecode);
    // cfg is a Graphviz DOT string; ast is embedded as a real JSON tree rooted at a Root node.
    CHECK(Contains(res.body, "\"cfg\":\"digraph"));
    CHECK(Contains(res.body, "\"ast\":{\"kind\":\"Root\""));
    CHECK(Contains(res.body, "\"nodeKind\":\"IfStatement\""));
}

TEST_CASE("Server: a reused decompiler produces identical results across requests", "[Server][Decompile][Integration]") {
    // Interleaving another script must not change a later result on the same decompiler.
    const auto first = CompileVanilla(kSnippet);
    const auto second = CompileVanilla("local t = {1, 2, 3}\nfor i = 1, #t do\n    print(t[i])\nend\nreturn t\n");
    const auto runOnce = [](const std::string &bytecode) {
        const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode)));
        CheckResponse(res, bytecode);
        const auto json = boost::json::parse(res.body);
        const auto &value = json.at("result").at("decompilationOutput").as_string();
        return std::string(value.data(), value.size());
    };
    const std::string firstRun(runOnce(first));
    const std::string otherRun(runOnce(second));
    const std::string secondRun(runOnce(first));
    CHECK_FALSE(firstRun.empty());
    CHECK_FALSE(otherRun.empty());
    CHECK(firstRun == secondRun);
}

TEST_CASE("Server: the IR text dump is opt-in", "[Server][Decompile][Outputs][Integration]") {
    const auto bytecode = CompileVanilla(kSnippet);
    const auto plain = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode)));
    CheckResponse(plain, bytecode);
    CHECK(boost::json::parse(plain.body).at("result").at("irOutput").as_string().empty());

    const auto withIR = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode), ",\"outputs\":[\"ir\"]"));
    CheckResponse(withIR, bytecode);
    const auto ir = boost::json::parse(withIR.body).at("result").at("irOutput").as_string();
    CHECK_FALSE(ir.empty());
    CHECK(std::string(ir.data(), ir.size()).find("Fission IR Viewer") != std::string::npos);
}

TEST_CASE("Server: outputs=[debug] adds bounded decompiler notes", "[Server][Decompile][Outputs][Integration]") {
    const auto bytecode = CompileVanilla(kSnippet);
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode), ",\"outputs\":[\"debug\"]"));
    CheckResponse(res, bytecode);
    CHECK(Contains(res.body, "\"debugNotes\":\"[Pipeline]"));
    CHECK(Contains(res.body, "[CFA]"));
    CHECK(Contains(res.body, "[SSA]"));
    CHECK(Contains(res.body, "[AST]"));
}

TEST_CASE("Server: undeserializable bytecode maps to a 4xx/5xx error, not a crash", "[Server][Decompile]") {
    // valid base64 but not a real Luau chunk -> the deserializer rejects it. The server must answer
    // with an error status and an ok:false body, never take the process down.
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(std::string("\x00\x00\x00\x00", 4))));
    INFO(res.body);
    CHECK((res.status == 422 || res.status == 500));
    CHECK(Contains(res.body, "\"ok\":false"));
}

TEST_CASE("Server: Luau script errors include compiler diagnostic", "[Server][Decompile]") {
    const std::string diagnostic = ":1: Incomplete statement: expected assignment or a function call";
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(std::string(1, '\0') + diagnostic), ",\"outputs\":[\"debug\"]"));
    INFO(res.body);
    CHECK(res.status == 422);
    CHECK(Contains(res.body, "Nothing to decompile, bytecode is a script error: " + diagnostic));
    CHECK(Contains(res.body, "\"debugNotes\":\"[Pipeline]"));
    CHECK(Contains(res.body, "compiler input contains an error diagnostic instead of bytecode"));
}

TEST_CASE("Server: a per-request timeout is accepted and clamped to the server max", "[Server][Decompile][Integration]") {
    // Verify that timeout parsing and clamping preserve a successful request.
    const auto bytecode = CompileVanilla(kSnippet);
    const auto res = Handle("POST", "/decompile", DecompileBody(Base64Encode(bytecode), ",\"timeout\":5"));
    CheckResponse(res, bytecode);
}

// Admission control

TEST_CASE("Server: admission caps how many decompiles run at once", "[Server][Admission]") {
    Fission::Server::DecompileGate gate{2, 0, 64ull * 1024 * 1024};
    const auto noWait = std::chrono::milliseconds(0);
    CHECK(gate.Acquire(1024, noWait));
    CHECK(gate.Acquire(1024, noWait));
    CHECK(gate.Active() == 2);
    CHECK_FALSE(gate.Acquire(1024, noWait));
    gate.Release(1024);
    CHECK(gate.Active() == 1);
    CHECK(gate.Acquire(1024, noWait));
}

TEST_CASE("Server: admission enforces the aggregate memory budget", "[Server][Admission]") {
    Fission::Server::DecompileGate gate{8, 0, 1000};
    const auto noWait = std::chrono::milliseconds(0);
    CHECK(gate.Acquire(400, noWait));
    CHECK(gate.Acquire(400, noWait));
    // A third 400-byte decompile would exceed the 1000-byte budget.
    CHECK_FALSE(gate.Acquire(400, noWait));
    gate.Release(400);
    CHECK(gate.Acquire(400, noWait));
    // A request larger than the whole budget never fits; the server rejects it before the gate.
    gate.Release(400);
    gate.Release(400);
    CHECK_FALSE(gate.Acquire(5000, noWait));

    Fission::Server::DecompileGate unlimited{8, 0, 0};
    CHECK(unlimited.Acquire(5000, noWait));
}

TEST_CASE("Server: the memory estimate scales with bytecode size", "[Server][Admission]") {
    const auto small = Fission::Server::EstimateDecompileFootprint(1024);
    const auto large = Fission::Server::EstimateDecompileFootprint(1024 * 1024);
    CHECK(small > 0);
    CHECK(large > small);
    // Decoded bytecode is ~3/4 of the base64 body, and the footprint multiplier is fixed.
    CHECK(large == ((1024ull * 1024 / 4) * 3) * 256);
}

// A model-only budget cannot see allocator high-water marks, so admission consults the measured
// resident set whenever a probe is supplied.
TEST_CASE("Server: admission throttles on measured resident memory", "[Server][Admission][Memory]") {
    std::atomic<std::uint64_t> resident{512ull * 1024 * 1024};
    Fission::Server::DecompileGate gate{2, 4, 1024ull * 1024 * 1024, [&resident] { return resident.load(); }};
    const auto noWait = std::chrono::milliseconds(0);

    // 512 MiB resident + a 128 MiB estimate leaves 384 MiB of the 1 GiB budget.
    CHECK(gate.Acquire(128ull << 20, noWait));
    // Another 600 MiB overshoots the resident budget even though both estimates alone would fit.
    CHECK_FALSE(gate.Acquire(600ull << 20, noWait));
    // A measured drop admits the request while the first decompile is still active.
    resident.store(64ull << 20);
    CHECK(gate.Acquire(600ull << 20, noWait));
    gate.Release(600ull << 20);
    gate.Release(128ull << 20);

    // Retained pages above the budget must not deadlock an idle gate; the next decompile reuses them.
    resident.store(8ull << 30);
    CHECK(gate.Acquire(1ull << 20, noWait));
    gate.Release(1ull << 20);

    // A request larger than the entire budget is refused instead of waited for.
    CHECK_FALSE(gate.Acquire(2ull << 30, noWait));
}

TEST_CASE("Server: admission waits for measured memory to drop instead of failing fast", "[Server][Admission][Memory]") {
    std::atomic<std::uint64_t> resident{512ull * 1024 * 1024};
    Fission::Server::DecompileGate gate{2, 4, 1024ull * 1024 * 1024, [&resident] { return resident.load(); }};
    REQUIRE(gate.Acquire(128ull << 20, std::chrono::milliseconds(0)));

    std::thread dropper([&resident] {
        std::this_thread::sleep_for(std::chrono::milliseconds(60));
        resident.store(64ull << 20);
    });
    const auto start = std::chrono::steady_clock::now();
    CHECK(gate.Acquire(600ull << 20, std::chrono::seconds(2)));
    const auto waited = std::chrono::steady_clock::now() - start;
    dropper.join();
    CHECK(waited >= std::chrono::milliseconds(30));
    CHECK(gate.Active() == 2);
    gate.Release(600ull << 20);
    gate.Release(128ull << 20);
}

#if defined(_WIN32) || defined(__APPLE__) || defined(__linux__)
TEST_CASE("Server: the resident-set probe reports real memory", "[Server][Admission][Memory]") { CHECK(Fission::Server::CurrentResidentBytes() > 0); }
#endif
