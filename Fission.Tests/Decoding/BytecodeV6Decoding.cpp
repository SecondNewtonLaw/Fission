//
// Created by Dottik on 04/17/2026.
//

#include "../Decompiler/IntegrationTestSupport.hpp"
#include "Deserializer.hpp"
#include "Luau/BytecodeBuilder.h"
#include <catch2/catch_test_macros.hpp>

TEST_CASE("V6 - constants check", "[BytecodeDecoder]") {
    /*
       V6 bytecode for `print(\"hi\", 0, vector.create(1,1,1), { a = 2 }, nil, 0.2)`
       0x06, 0x03, 0x05, 0x05, 0x70, 0x72, 0x69, 0x6e, 0x74, 0x02, 0x68, 0x69, 0x06, 0x76, 0x65, 0x63, 0x74, 0x6f, 0x72, 0x06, 0x63, 0x72, 0x65, 0x61, 0x74,
       0x65, 0x01, 0x61, 0x00, 0x01, 0x07, 0x00, 0x00, 0x01, 0x02, 0x00, 0x14, 0x41, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x40, 0x05,
       0x01, 0x02, 0x00, 0x04, 0x02, 0x00, 0x00, 0x04, 0x04, 0x01, 0x00, 0x04, 0x05, 0x01, 0x00, 0x04, 0x06, 0x01, 0x00, 0x44, 0x36, 0x00, 0x02, 0x0c, 0x03,
       0x05, 0x00, 0x00, 0x10, 0x30, 0x80, 0x15, 0x03, 0x04, 0x02, 0x36, 0x04, 0x07, 0x00, 0x04, 0x05, 0x02, 0x00, 0x10, 0x05, 0x04, 0x80, 0x06, 0x00, 0x00,
       0x00, 0x02, 0x05, 0x00, 0x00, 0x05, 0x06, 0x08, 0x00, 0x15, 0x00, 0x07, 0x01, 0x16, 0x00, 0x01, 0x00, 0x09, 0x03, 0x01, 0x04, 0x00, 0x00, 0x00, 0x40,
       0x03, 0x02, 0x03, 0x03, 0x03, 0x04, 0x04, 0x00, 0x10, 0x30, 0x80, 0x03, 0x05, 0x05, 0x01, 0x06, 0x02, 0x9a, 0x99, 0x99, 0x99, 0x99, 0x99, 0xc9, 0x3f,
       0x00, 0x01, 0x00, 0x01, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x01, 0x00, 0x00, 0x00, 0x00, 0x00
     */

    std::vector<uint8_t> bytecodeBinary = {0x06, 0x03, 0x05, 0x05, 0x70, 0x72, 0x69, 0x6e, 0x74, 0x02, 0x68, 0x69, 0x06, 0x76, 0x65, 0x63, 0x74, 0x6f, 0x72,
                                           0x06, 0x63, 0x72, 0x65, 0x61, 0x74, 0x65, 0x01, 0x61, 0x00, 0x01, 0x07, 0x00, 0x00, 0x01, 0x02, 0x00, 0x14, 0x41,
                                           0x00, 0x00, 0x00, 0x0c, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x40, 0x05, 0x01, 0x02, 0x00, 0x04, 0x02, 0x00, 0x00,
                                           0x04, 0x04, 0x01, 0x00, 0x04, 0x05, 0x01, 0x00, 0x04, 0x06, 0x01, 0x00, 0x44, 0x36, 0x00, 0x02, 0x0c, 0x03, 0x05,
                                           0x00, 0x00, 0x10, 0x30, 0x80, 0x15, 0x03, 0x04, 0x02, 0x36, 0x04, 0x07, 0x00, 0x04, 0x05, 0x02, 0x00, 0x10, 0x05,
                                           0x04, 0x80, 0x06, 0x00, 0x00, 0x00, 0x02, 0x05, 0x00, 0x00, 0x05, 0x06, 0x08, 0x00, 0x15, 0x00, 0x07, 0x01, 0x16,
                                           0x00, 0x01, 0x00, 0x09, 0x03, 0x01, 0x04, 0x00, 0x00, 0x00, 0x40, 0x03, 0x02, 0x03, 0x03, 0x03, 0x04, 0x04, 0x00,
                                           0x10, 0x30, 0x80, 0x03, 0x05, 0x05, 0x01, 0x06, 0x02, 0x9a, 0x99, 0x99, 0x99, 0x99, 0x99, 0xc9, 0x3f, 0x00, 0x01,
                                           0x00, 0x01, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                                           0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00};
    std::string bytecode;
    bytecode.resize(bytecodeBinary.size());
    memcpy(bytecode.data(), bytecodeBinary.data(), bytecodeBinary.size());

    Deserializer deserializer{};
    DeserializedBytecode *deserialized;
    auto dOpt = deserializer.Deserialize(bytecode);
    REQUIRE(dOpt);
    deserialized = &*dOpt;

    INFO("Checking Deserialized Metadata");
    REQUIRE(deserialized->functions.data() == deserialized->lpMainFunction);

    auto lpMain = deserialized->lpMainFunction;

    REQUIRE(lpMain->constants.size() == 9);
    REQUIRE(lpMain->constants[0].kType == LUA_TSTRING);
    REQUIRE(lpMain->constants[0].GetValue<std::string>() == "print");
    REQUIRE(lpMain->constants[1].kType == LUA_TNIL);
    REQUIRE(lpMain->constants[2].kType == LUA_TSTRING);
    REQUIRE(lpMain->constants[2].GetValue<std::string>() == "hi");
    REQUIRE(lpMain->constants[3].kType == LUA_TSTRING);
    REQUIRE(lpMain->constants[3].GetValue<std::string>() == "vector");
    REQUIRE(lpMain->constants[4].kType == LUA_TSTRING);
    REQUIRE(lpMain->constants[4].GetValue<std::string>() == "create");
    REQUIRE(lpMain->constants[5].kType == LUA_TNIL);
    REQUIRE(lpMain->constants[6].kType == LUA_TSTRING);
    REQUIRE(lpMain->constants[6].GetValue<std::string>() == "a");
    REQUIRE(lpMain->constants[7].kType == LUA_TTABLE);
    REQUIRE(lpMain->constants[8].kType == LUA_TNUMBER);
    REQUIRE(lpMain->constants[8].GetValue<double>() <= 0.2 + std::numeric_limits<double>::epsilon());
    REQUIRE(lpMain->constants[8].GetValue<double>() >= 0.2 - std::numeric_limits<double>::epsilon());
    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("V6 - metadata check", "[BytecodeDecoder]") {
    /*
        V6 bytecode for `print'Hello, world!'`

          06 03 02 05   70 72 69 6e   74 0d 48 65   6c 6c 6f 2c   │ ····print·Hello, │
          20 77 6f 72   6c 64 21 00   01 02 00 00   01 02 00 06   │  world!········· │
          41 00 00 00   0c 00 01 00   00 00 00 40   05 01 02 00   │ A··········@···· │
          15 00 02 01   16 00 01 00   03 03 01 04   00 00 00 40   │ ···············@ │
          03 02 00 01   00 01 18 00   00 00 00 00   00 01 00 00   │ ················ │
          00 00 00

     */
    std::vector<uint8_t> bytecodeBinary = {0x06, 0x03, 0x02, 0x05, 0x70, 0x72, 0x69, 0x6e, 0x74, 0x0d, 0x48, 0x65, 0x6c, 0x6c, 0x6f, 0x2c, 0x20,
                                           0x77, 0x6f, 0x72, 0x6c, 0x64, 0x21, 0x00, 0x01, 0x02, 0x00, 0x00, 0x01, 0x02, 0x00, 0x06, 0x41, 0x00,
                                           0x00, 0x00, 0x0c, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x40, 0x05, 0x01, 0x02, 0x00, 0x15, 0x00, 0x02,
                                           0x01, 0x16, 0x00, 0x01, 0x00, 0x03, 0x03, 0x01, 0x04, 0x00, 0x00, 0x00, 0x40, 0x03, 0x02, 0x00, 0x01,
                                           0x00, 0x01, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00};
    std::string bytecode;
    bytecode.resize(bytecodeBinary.size());
    memcpy(bytecode.data(), bytecodeBinary.data(), bytecodeBinary.size());

    Deserializer deserializer{};
    DeserializedBytecode *deserialized;
    auto dOpt = deserializer.Deserialize(bytecode);
    REQUIRE(dOpt);
    deserialized = &*dOpt;

    INFO("Checking Deserialized Metadata");
    REQUIRE(deserialized->bytecodeVersion == 6);
    REQUIRE(deserialized->lpMainFunction != nullptr);
    REQUIRE(deserialized->typesVersion == 3); // v6 bytecode uses tt v3
    REQUIRE(deserialized->functions.size() == 1);
    REQUIRE(deserialized->functions.data() == deserialized->lpMainFunction);

    REQUIRE(deserialized->stringTable.size() == 2);           // method + string used.
    REQUIRE(deserialized->stringTable[0] == "print");         // first string used
    REQUIRE(deserialized->stringTable[1] == "Hello, world!"); // second string used

    INFO("Checking runtime userdata mappings");
    for (size_t i = 0; i < deserialized->userdataMappings.size(); i++) {
        REQUIRE(deserialized->userdataMappings.at(i) == 0); // no ud mappings.
    }

    INFO("Checking lpMain metadata");
    REQUIRE(deserialized->lpMainFunction->bIsMain);
    REQUIRE(deserialized->lpMainFunction->bytecodeId == 0);
    REQUIRE(deserialized->lpMainFunction->isvararg);
    REQUIRE(deserialized->lpMainFunction->nups == 0);
    REQUIRE(deserialized->lpMainFunction->numparams == 0);
    REQUIRE(deserialized->lpMainFunction->upvalueNames.empty());
    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("Type metadata emits executable Luau annotations", "[BytecodeDecoder][Integration]") {
    fuzz::EnableLuauFlags();
    for (uint8_t type :
         {uint8_t(LBC_TYPE_TAGGED_USERDATA_BASE), uint8_t(LBC_TYPE_TAGGED_USERDATA_BASE | LBC_TYPE_OPTIONAL_BIT), uint8_t(LBC_TYPE_NUMBER),
          uint8_t(LBC_TYPE_STRING)}) {
        INFO("type byte " << int(type));
        Luau::BytecodeBuilder builder;
        const auto child = builder.beginFunction(1, false);
        builder.setFunctionTypeInfo(std::string{char(LBC_TYPE_FUNCTION), char(1), char(type)});
        builder.emitABC(LOP_RETURN, 0, 2, 0);
        builder.endFunction(1, 0);
        const auto main = builder.beginFunction(0, false);
        const auto childIndex = builder.addChildFunction(child);
        builder.emitAD(LOP_NEWCLOSURE, 0, static_cast<int16_t>(childIndex));
        builder.emitABC(LOP_RETURN, 0, 2, 0);
        builder.endFunction(1, 0);
        builder.setMainFunction(main);
        builder.finalize();
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::InferTypes);
        REQUIRE(result.resultCode == DecompileResult::Success);
        CHECK(result.decompilationOutput.find("/*") == std::string::npos);
        Deserializer deserializer;
        auto decoded = deserializer.Deserialize(builder.getBytecode());
        REQUIRE(decoded.has_value());
        const auto &metadata = decoded->functions.at(0).typeinfo;
        REQUIRE_FALSE(metadata.empty());
        REQUIRE(static_cast<uint8_t>(metadata.back()) == type);
        const auto annotation = Deserializer::GetBytecodeTypeName(static_cast<uint8_t>(metadata.back()));
        if ((type & ~LBC_TYPE_OPTIONAL_BIT) == LBC_TYPE_TAGGED_USERDATA_BASE) {
            CHECK(annotation.find("any --[[ userdata, unmapped ]]") != std::string::npos);
            if (type & LBC_TYPE_OPTIONAL_BIT)
                CHECK(annotation.back() == '?');
        }
        integration_test::CheckSource(
            "return function(value: " + annotation + ") return value end", result.decompilationOutput, Luau::CompileOptions{1, 2},
            "local f=__integration_subject(); print(f(7),f('value'),f(nil))"
        );
    }
}

TEST_CASE("Source nested past the Luau parser limit is refused, not returned", "[BytecodeDecoder][Hostile]") {
    Luau::BytecodeBuilder builder;
    uint32_t inner = builder.beginFunction(0, false);
    builder.emitABC(LOP_RETURN, 0, 1, 0);
    builder.endFunction(1, 0);
    for (int depth = 0; depth < 700; ++depth) {
        const auto outer = builder.beginFunction(0, false);
        builder.emitAD(LOP_NEWCLOSURE, 0, static_cast<int16_t>(builder.addChildFunction(inner)));
        builder.emitABC(LOP_RETURN, 0, 2, 0);
        builder.endFunction(1, 0);
        inner = outer;
    }
    builder.setMainFunction(inner);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    CHECK(result.resultCode != DecompileResult::Success);
    CHECK(result.errorMessage.find("nests deeper than the Luau parser accepts") != std::string::npos);
}

TEST_CASE("Malformed operands the VM cannot execute are rejected", "[BytecodeDecoder][Hostile]") {
    const std::pair<const char *, std::string> cases[] = {
        {"namecall method is a number",
         std::string("\x0e\x03\x00\x00\x01\x2f\x04\x00\x00\x00\x00\x00\x06\x35\x00\x00\x00\x00\x00\x00\x00\x14\x01\x00\x00\x00\x00\x00\x00\x15\x01\x02\x01\x16\x00\x01"
                     "\x00\x01\x02\x00\x00\x00\x00\x00\x00\xf0\x3f\x00\x01\x00\x00\x00\x00\x00",
                     54)},
        {"GETVARARGS without PREPVARARGS",
         std::string("\x0e\x03\x00\x00\x01\x16\x04\x00\x00\x01\x00\x00\x02\x3f\x00\x03\x00\x16\x00\x03\x00\x00\x00\x01\x00\x00\x00\x00\x00", 29)},
        {"inverted CONCAT range",
         std::string("\x0e\x03\x00\x00\x01\x1e\x04\x00\x00\x00\x00\x00\x04\x04\x01\x01\x00\x04\x02\x02\x00\x31\x00\x02\x01\x16\x00\x02\x00\x00\x00\x01\x00\x00\x00\x00\x00",
                     37)},
        {"SETUPVAL into a by-value capture",
         std::string("\x0e\x03\x02\x03\x69\x6e\x63\x03\x67\x65\x74\x00\x03\x35\x02\x00\x01\x00\x00\x00\x05\x09\x01\x00\x00\x27\x00\x01\x00\x0a\x00\x00\x00\x09\x00\x00"
                     "\x00\x16\x00\x02\x00\x01\x02\x00\x00\x00\x00\x00\x00\xf0\x3f\x00\x02\x01\x01\x18\x00\x00\x00\x01\x00\x03\x00\x00\x00\x00\x00\x1d\x01\x00\x01\x00"
                     "\x00\x00\x02\x09\x00\x00\x00\x16\x00\x02\x00\x00\x00\x06\x02\x01\x18\x00\x00\x07\x00\x00\x00\x00\x00\x6f\x06\x00\x00\x01\x0a\x00\x10\x41\x00\x00"
                     "\x00\x04\x00\x00\x00\x13\x01\x00\x00\x46\x00\x00\x00\x13\x02\x01\x00\x46\x01\x00\x00\x06\x03\x01\x00\x15\x03\x01\x01\x06\x03\x01\x00\x15\x03\x01"
                     "\x01\x06\x05\x02\x00\x15\x05\x01\x02\x29\x04\x05\x00\x21\x03\x04\x00\x0b\x00\x00\x00\x16\x03\x02\x00\x01\x02\x00\x00\x00\x00\x00\x00\x59\x40\x02"
                     "\x00\x01\x01\x00\x01\x18\x00\x00\x01\x00\x04\x00\x03\x00\x01\x00\x01\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x1f\x02",
                     210)},
    };
    for (const auto &[name, bytecode] : cases) {
        INFO(name);
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode);
        CHECK(result.resultCode != DecompileResult::Success);
        CHECK(result.decompilationOutput.find("malformed bytecode") != std::string::npos);
    }
}

TEST_CASE("A multret consumer without a producer in file order still decompiles", "[BytecodeDecoder][Hostile]") {
    // the VM reads whatever stack top is current; shuffled layouts and dead copies put consumers before their producers
    const std::string bytecode(
        "\x0e\x03\x00\x00\x01\x22\x04\x00\x00\x00\x00\x00\x05\x35\x00\x00\x00\x00\x00\x00\x00\x06\x01\x00\x00\x15\x01\x01\x02\x16\x01\x00\x00\x00\x00\x01"
        "\x00\x00\x00\x00\x00",
        41
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    CHECK(result.resultCode == DecompileResult::Success);
}

TEST_CASE("A numeric for whose body writes its hidden registers lifts as a while loop", "[BytecodeDecoder][Hostile]") {
    // `s = 0; for i = 1, <limit> do <write>; s += i end; return s`, with the body op rewritten to target R(A)..R(A+2)
    const auto forWithBody = [](char limit, const std::string &bodyOp, char trailer) {
        return std::string("\x0e\x03\x00\x00\x01\x4f\x05\x00\x00\x01\x08\x00\x0a\x41\x00\x00\x00\x04\x00\x00\x00\x04\x03\x01\x00\x04\x01", 27) + limit +
               std::string("\x00\x04\x02\x01\x00\x38\x01\x03\x00", 9) + bodyOp +
               std::string("\x21\x00\x00\x03\x39\x01\xfd\xff\x16\x00\x02\x00\x01\x02\x00\x00\x00\x00\x00\x00\xf0\x3f\x00\x01\x00\x01\x18\x00\x00\x01\x00\x00\x00"
                           "\x01\x01\xfe\x04\x01\x00\x00\x00\x00\x00",
                           43) +
               trailer + '\0';
    };
    const std::pair<const char *, std::string> cases[] = {
        {"index", forWithBody('\x0a', std::string("\x27\x03\x03\x00", 4), '\x1e')},
        {"limit", forWithBody('\x14', std::string("\x28\x01\x01\x00", 4), '\x3c')},
        {"step negated", forWithBody('\x14', std::string("\x33\x02\x02\x00", 4), '\x3c')},
    };
    for (const auto &[name, bytecode] : cases)
        REQUIRE(bytecode.size() == 86);
    for (const auto &[name, bytecode] : cases) {
        INFO(name);
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode);
        REQUIRE(result.resultCode == DecompileResult::Success);
        CHECK(result.decompilationOutput.find("while ") != std::string::npos);
        integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{}, "", "print(__integration_subject())");
    }
}

TEST_CASE("A generic for whose body writes its control register lifts as a while loop", "[BytecodeDecoder][Hostile]") {
    // `for v in iter, 10, c do c += 1; s += v end` with the body's `c += 1` retargeted at the hidden control register
    const std::string bytecode(
        "\x0e\x03\x01\x04\x69\x74\x65\x72\x00\x02\x3d\x03\x02\x00\x00\x08\x00\x06\x20\x01\x03\x00\x00\x00\x00\x00\x27\x02\x01\x00\x16\x02\x02\x00\x02\x02\x00\x00"
        "\x16\x02\x02\x00\x01\x02\x00\x00\x00\x00\x00\x00\xf0\x3f\x00\x01\x01\x01\x18\x00\x00\x01\x00\x02\x00\x02\x00\x00\x00\x00\x00\x83\x80\x04\x5c\x08\x00"
        "\x00\x01\x08\x00\x0c\x41\x00\x00\x00\x40\x00\x00\x00\x04\x01\x00\x00\x06\x02\x00\x00\x04\x03\x0a\x00\x04\x04\x00\x00\x4c\x02\x02\x00\x27\x04\x04\x01"
        "\x21\x01\x01\x05\x3a\x02\xfd\xff\x01\x00\x00\x00\x16\x01\x02\x00\x02\x06\x00\x02\x00\x00\x00\x00\x00\x00\xf0\x3f\x01\x00\x01\x00\x01\x18\x00\x00\x06"
        "\x01\x00\x00\x00\x01\x01\xfe\x00\x04\x01\x00\x00\x00\x00\x00\x13\x01",
        166
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(result.decompilationOutput.find("while true do") != std::string::npos);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{}, "", "print(__integration_subject())");
}

TEST_CASE("Loop closures keep the upvalue cells and identities the VM gives them", "[BytecodeDecoder][Hostile]") {
    const std::pair<const char *, std::string> cases[] = {
        // the per-iteration CLOSEUPVALS is a NOP, so every iteration's closure shares one cell
        {"closeupvals removed",
         std::string("\x0e\x03\x00\x00\x02\x1d\x01\x00\x01\x00\x00\x00\x02\x09\x00\x00\x00\x16\x00\x02\x00\x00\x00\x07\x00\x01\x18\x00\x00\x08\x00\x00\x00\x00\x00\x9a\x01\x08"
                     "\x00\x00\x01\x08\x00\x17\x41\x00\x00\x00\x35\x00\x00\x00\x00\x00\x00\x00\x04\x01\x00\x00\x04\x04\x01\x00\x04\x02\x03\x00\x04\x03\x01\x00\x38\x02\x0e\x00"
                     "\x29\x05\x04\x00\x04\x06\x01\x00\x20\x06\x05\x00\x04\x00\x00\x00\x28\x07\x04\x01\x0d\x06\x00\x07\x15\x06\x01\x02\x21\x01\x01\x06\x13\x06\x00\x00\x46\x01"
                     "\x05\x00\x0e\x06\x00\x04\x27\x05\x05\x01\x00\x00\x00\x00\x39\x02\xf2\xff\x16\x01\x02\x00\x02\x02\x00\x00\x00\x00\x00\x00\x24\x40\x02\x00\x00\x00\x00\x00"
                     "\x00\xf0\x3f\x01\x00\x01\x00\x01\x18\x00\x00\x00\x00\x01\x00\x00\x00\x01\x01\x00\x00\x01\x00\x00\x00\x02\x00\x00\x03\x00\xf8\x0a\x01\x00\x00\x00\x00\x00"
                     "\x4c\x01",
                     192)},
        // an upvalue-free closure built by NEWCLOSURE is a fresh function each iteration
        {"newclosure identity",
         std::string("\x0e\x03\x00\x00\x02\x1e\x01\x00\x00\x00\x08\x00\x02\x04\x00\x01\x00\x16\x00\x02\x00\x00\x00\x03\x00\x01\x18\x00\x00\x04\x00\x00\x00\x00\x00\x00\x6c\x05"
                     "\x00\x00\x01\x08\x00\x11\x41\x00\x00\x00\x35\x00\x00\x00\x02\x00\x00\x00\x04\x03\x01\x00\x04\x01\x02\x00\x04\x02\x01\x00\x38\x01\x03\x00\x13\x04\x00\x00"
                     "\x0e\x04\x00\x03\x39\x01\xfd\xff\x11\x02\x00\x00\x11\x03\x00\x01\x1b\x02\x02\x00\x03\x00\x00\x00\x03\x01\x00\x01\x03\x01\x01\x00\x16\x01\x02\x00\x01\x06"
                     "\x00\x01\x00\x01\x00\x01\x18\x00\x00\x00\x01\x00\x00\x00\x01\x00\xff\x05\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x25\x01",
                     146)},
    };
    for (const auto &[name, bytecode] : cases) {
        INFO(name);
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode);
        REQUIRE(result.resultCode == DecompileResult::Success);
        integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{2, 1}, "", "print(__integration_subject())");
    }
}

TEST_CASE("A NAMECALL with no CALL lifts as a method lookup", "[BytecodeDecoder][Hostile]") {
    const std::string bytecode(
        "\x0e\x03\x01\x01\x6d\x00\x02\x30\x03\x01\x01\x00\x00\x00\x04\x09\x02\x00\x00\x27\x01\x02\x00\x0a\x01\x00\x00\x16\x00\x02\x00\x01\x02\x00\x00\x00\x00\x00"
        "\x00\xf0\x3f\x00\x03\x01\x01\x18\x00\x00\x00\x01\x04\x00\x00\x00\x00\x00\x58\x04\x00\x00\x01\x0a\x00\x0d\x41\x00\x00\x00\x04\x00\x00\x00\x35\x01\x01\x00"
        "\x00\x00\x00\x00\x13\x02\x00\x00\x46\x01\x00\x00\x10\x02\x01\x8c\x00\x00\x00\x00\x14\x02\x01\x8c\x00\x00\x00\x00\x00\x00\x00\x00\x0b\x00\x00\x00\x16\x00"
        "\x02\x00\x01\x03\x01\x01\x00\x01\x00\x01\x18\x00\x00\x01\x00\x01\x00\x00\x00\x04\x00\x00\x01\x00\x01\x00\x00\x00\x00\x00\x19\x01",
        146
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find(".m\n") != std::string::npos);
    CHECK(result.decompilationOutput.find("nil") == std::string::npos);
}

TEST_CASE("A FASTCALL whose CALL names another builtin lifts the builtin the VM runs", "[BytecodeDecoder][Hostile]") {
    // FASTCALL1 math.floor guarding `math.round(x)`
    const std::string bytecode(
        "\x0e\x03\x04\x03\x32\x2e\x35\x08\x74\x6f\x6e\x75\x6d\x62\x65\x72\x04\x6d\x61\x74\x68\x05\x72\x6f\x75\x6e\x64\x00\x01\x61\x03\x00\x00\x01\x02\x00\x0c\x41"
        "\x00\x00\x00\x05\x01\x00\x00\x49\x3e\x01\x02\x0c\x00\x02\x00\x00\x00\x10\x40\x15\x00\x02\x02\x49\x0c\x00\x03\x06\x02\x00\x00\x0c\x01\x05\x00\x00\x10\x30"
        "\x80\x15\x01\x02\x00\x16\x01\x00\x00\x06\x03\x01\x03\x02\x04\x00\x00\x10\x40\x03\x03\x03\x04\x04\x00\x10\x30\x80\x00\x01\x00\x01\x18\x00\x00\x00\x00\x00"
        "\x00\x01\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00",
        128
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find("math.floor(") != std::string::npos);
    CHECK(result.decompilationOutput.find("math.round") == std::string::npos);
}

TEST_CASE("Opcode flags that change what the VM does survive lifting", "[BytecodeDecoder][Hostile]") {
    struct Case {
        const char *name;
        std::string bytecode;
        const char *expected;
        const char *forbidden;
    };
    const Case cases[] = {
        {"FORGLOOP ipairs bit on a pairs loop",
         std::string("\x0e\x03\x02\x01\x78\x05\x70\x61\x69\x72\x73\x00\x01\x81\x01\x07\x00\x00\x01\x08\x00\x14\x41\x00\x00\x00\x35\x00\x01\x00\x02\x00\x00\x00\x04\x01"
                     "\x0a\x00\x04\x02\x14\x00\x37\x00\x01\x03\x01\x00\x00\x00\x04\x03\x05\x00\x10\x03\x00\x99\x00\x00\x00\x00\x04\x01\x00\x00\x0c\x02\x02\x00\x00\x00"
                     "\x10\x40\x06\x03\x00\x00\x15\x02\x02\x04\x3d\x02\x01\x00\x21\x01\x01\x06\x3a\x02\xfe\xff\x02\x00\x00\x80\x16\x01\x02\x00\x03\x03\x01\x03\x02\x04"
                     "\x00\x00\x10\x40\x00\x01\x00\x01\x18\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x01\x00\x00\x00\x00\x01\xff\x00\x03\x01\x00\x00\x00\x00\x00\x18"
                     "\x00",
                     145),
         "ipairs(", " pairs("},
        {"JUMPXEQKS against a number constant",
         std::string("\x0e\x03\x05\x01\x35\x08\x74\x6f\x6e\x75\x6d\x62\x65\x72\x04\x66\x69\x76\x65\x02\x65\x71\x02\x6e\x65\x00\x01\x68\x02\x00\x00\x01\x0a\x00\x0c"
                     "\x41\x00\x00\x00\x05\x01\x00\x00\x49\x3e\x01\x02\x0c\x00\x02\x00\x00\x00\x10\x40\x15\x00\x02\x02\x50\x00\x03\x00\x06\x00\x00\x80\x05\x01\x04\x00"
                     "\x16\x01\x02\x00\x05\x01\x05\x00\x16\x01\x02\x00\x07\x03\x01\x03\x02\x04\x00\x00\x10\x40\x03\x03\x03\x04\x03\x05\x02\x00\x00\x00\x00\x00\x00\x14"
                     "\x40\x00\x01\x00\x01\x18\x00\x00\x00\x00\x00\x00\x01\x00\x01\x00\x02\x00\x01\x00\x00\x00\x00\x00\x04\x00",
                     133),
         "return \"ne\"", "\"eq\""},
        {"GETIMPORT of a global the program reassigns",
         std::string("\x0e\x03\x02\x06\x68\x6f\x6f\x6b\x65\x64\x08\x74\x6f\x73\x74\x72\x69\x6e\x67\x00\x02\x20\x01\x00\x00\x00\x08\x00\x02\x05\x00\x00\x00\x16\x00"
                     "\x02\x00\x01\x03\x01\x00\x01\x00\x01\x18\x00\x00\x02\x00\x00\x00\x00\x00\x00\x4a\x03\x00\x00\x01\x02\x00\x09\x41\x00\x00\x00\x40\x00\x00\x00\x08"
                     "\x00\x00\x05\x01\x00\x00\x00\x0c\x01\x02\x00\x00\x00\x10\x40\x04\x02\x01\x00\x15\x01\x02\x00\x16\x01\x00\x00\x03\x06\x00\x03\x02\x04\x00\x00\x10"
                     "\x40\x01\x00\x01\x00\x01\x18\x00\x00\x03\x00\x01\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x01",
                     130),
         "import_tostring = tostring", "return tostring("},
        {"constant table template keyed by numbers",
         std::string("\x0e\x03\x03\x01\x61\x01\x62\x08\x74\x6f\x73\x74\x72\x69\x6e\x67\x00\x01\xb5\x01\x07\x00\x00\x01\x0a\x00\x18\x41\x00\x00\x00\x36\x00\x04\x00\x04"
                     "\x03\x0a\x00\x49\x3f\x03\x02\x0c\x02\x06\x00\x00\x00\x50\x40\x15\x02\x02\x02\x04\x04\x14\x00\x49\x3f\x04\x02\x0c\x03\x06\x00\x00\x00\x50\x40\x15"
                     "\x03\x02\x02\x11\x05\x00\x09\x49\x3f\x05\x02\x0c\x04\x06\x00\x00\x00\x50\x40\x15\x04\x02\x02\x11\x06\x00\x13\x49\x3f\x06\x02\x0c\x05\x06\x00\x00"
                     "\x00\x50\x40\x15\x05\x02\x02\x31\x01\x02\x05\x16\x01\x02\x00\x07\x03\x01\x02\x00\x00\x00\x00\x00\x00\x24\x40\x03\x02\x02\x00\x00\x00\x00\x00\x00"
                     "\x34\x40\x08\x02\x01\x01\x00\x00\x00\x03\x03\x00\x00\x00\x03\x03\x04\x00\x00\x50\x40\x00\x01\x00\x01\x18\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00"
                     "\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x19\x00",
                     202),
         "[10] = 10", "nil"},
        {"FASTCALL2K constant differing from the CALL argument",
         std::string("\x0e\x03\x04\x01\x33\x08\x74\x6f\x6e\x75\x6d\x62\x65\x72\x04\x6d\x61\x74\x68\x03\x6d\x61\x78\x00\x01\x83\x01\x04\x00\x00\x01\x0a\x00\x0f\x41\x00"
                     "\x00\x00\x05\x01\x00\x00\x49\x3e\x01\x02\x0c\x00\x02\x00\x00\x00\x10\x40\x15\x00\x02\x02\x4b\x12\x00\x05\x07\x00\x00\x00\x06\x02\x00\x00\x05\x03"
                     "\x03\x00\x0c\x01\x06\x00\x00\x14\x40\x80\x15\x01\x03\x02\x05\x02\x07\x00\x16\x01\x03\x00\x08\x03\x01\x03\x02\x04\x00\x00\x10\x40\x02\x00\x00\x00"
                     "\x00\x00\x00\x16\x40\x03\x03\x03\x04\x04\x00\x14\x40\x80\x02\x00\x00\x00\x00\x00\x20\x59\x40\x00\x01\x00\x01\x18\x00\x00\x00\x00\x00\x00\x01\x00"
                     "\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x04\x00",
                     159),
         ", 100.5), 100.5", "5.5)"},
    };
    for (const auto &[name, bytecode, expected, forbidden] : cases) {
        INFO(name);
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode);
        REQUIRE(result.resultCode == DecompileResult::Success);
        INFO(result.decompilationOutput);
        CHECK(result.decompilationOutput.find(expected) != std::string::npos);
        CHECK(result.decompilationOutput.find(forbidden) == std::string::npos);
    }
}

TEST_CASE("A numeric for whose back edge misses the body start runs its body once", "[BytecodeDecoder][Hostile]") {
    // `p = 1; for i = 9, 3, -2 do p = p * 2 + i end; return p`, with FORNLOOP's jump offset zeroed
    const std::string bytecode(
        "\x0e\x03\x00\x00\x01\x4f\x05\x00\x00\x01\x08\x00\x0a\x41\x00\x00\x00\x04\x00\x01\x00\x04\x03\x09\x00\x04\x01\x03\x00\x04\x02\xfe\xff\x38\x01\x03\x00"
        "\x29\x04\x00\x00\x21\x00\x04\x03\x39\x01\x00\x00\x16\x00\x02\x00\x01\x02\x00\x00\x00\x00\x00\x00\x00\x40\x00\x01\x00\x01\x18\x00\x00\x01\x00\x00\x00"
        "\x01\x00\xff\x03\x01\x00\x00\x00\x00\x00\x0c\x00",
        86
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode);
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(result.decompilationOutput.find("break") != std::string::npos);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{}, "", "print(__integration_subject())");
}