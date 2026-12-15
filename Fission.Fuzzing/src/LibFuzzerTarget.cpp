//
// Created by Dottik on 6/12/2026.
//

#define _CRT_SECURE_NO_WARNINGS

#include "Decompiler.hpp"

#include "Luau/Bytecode.h"

#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <initializer_list>
#include <iterator>
#include <string>
#include <utility>
#include <vector>

extern "C" size_t LLVMFuzzerMutate(uint8_t *data, size_t size, size_t maxSize);

namespace FissionFuzzTarget {
    struct Instruction {
        size_t offset;
        size_t index;
        uint32_t protoSize;
        size_t header;
    };

    struct Layout {
        std::vector<Instruction> instructions;
        // maxstacksize, numparams, nups, isvararg, flags of each proto
        std::vector<size_t> headers;
        // one-byte varints that name a proto: subfunction lists, closure constants and the main proto
        std::vector<size_t> protoRefs;
    };

    struct Cursor {
        const uint8_t *data;
        size_t size;
        size_t pos = 0;
        bool failed = false;

        uint8_t Byte() {
            if (pos >= size) {
                failed = true;
                return 0;
            }
            return data[pos++];
        }

        void Skip(size_t n) {
            if (n > size - pos) {
                failed = true;
                pos = size;
            } else {
                pos += n;
            }
        }

        uint32_t Varint() {
            uint32_t result = 0;
            for (int shift = 0; shift < 35 && !failed; shift += 7) {
                const uint8_t b = Byte();
                result |= static_cast<uint32_t>(b & 127) << shift;
                if (!(b & 128))
                    return result;
            }
            failed = true;
            return result;
        }
    };

    static void ProtoRef(Cursor &c, Layout &layout) {
        const size_t at = c.pos;
        (void)c.Varint();
        if (!c.failed && c.pos == at + 1)
            layout.protoRefs.push_back(at);
    }

    // Mirrors Deserializer::Deserialize closely enough to locate fields; mutations stay in place so lengths never shift.
    static bool Scan(const uint8_t *data, size_t size, Layout &layout) {
        Cursor c{data, size};
        const uint8_t version = c.Byte();
        if ((version < LBC_VERSION_MIN || version > LBC_VERSION_MAX) && version != LBC_VERSION_CLASSES)
            return false;
        const uint8_t typesVersion = version >= 4 ? c.Byte() : 0;
        for (uint32_t strings = c.Varint(); strings && !c.failed; --strings)
            c.Skip(c.Varint());
        if (typesVersion == 3)
            while (!c.failed && c.Byte() != 0)
                (void)c.Varint();

        for (uint32_t protos = c.Varint(); protos && !c.failed; --protos) {
            size_t end = 0;
            if (version >= 12) {
                const uint32_t protoSize = c.Varint();
                end = c.pos + protoSize;
            }
            const size_t header = c.pos;
            layout.headers.push_back(header);
            c.Skip(4);
            if (version >= 4) {
                c.Skip(1);
                c.Skip(c.Varint());
            }

            const uint32_t code = c.Varint();
            uint32_t decoded = 0;
            for (; decoded < code && !c.failed && c.pos + 4 <= size; ++decoded) {
                layout.instructions.push_back({c.pos, decoded, code, header});
                c.Skip(4);
            }
            if (decoded < code)
                return false;

            for (uint32_t constants = c.Varint(); constants && !c.failed; --constants) {
                switch (c.Byte()) {
                case LBC_CONSTANT_BOOLEAN:
                    c.Skip(1);
                    break;
                case LBC_CONSTANT_NUMBER:
                    c.Skip(8);
                    break;
                case LBC_CONSTANT_VECTOR:
                    c.Skip(16);
                    break;
                case LBC_CONSTANT_VECTORD:
                    c.Skip(32);
                    break;
                case LBC_CONSTANT_STRING:
                    (void)c.Varint();
                    break;
                case LBC_CONSTANT_IMPORT:
                    c.Skip(4);
                    break;
                case LBC_CONSTANT_TABLE:
                    for (uint32_t keys = c.Varint(); keys && !c.failed; --keys)
                        (void)c.Varint();
                    break;
                case LBC_CONSTANT_TABLE_WITH_CONSTANTS:
                    for (uint32_t keys = c.Varint(); keys && !c.failed; --keys) {
                        (void)c.Varint();
                        c.Skip(4);
                    }
                    break;
                case LBC_CONSTANT_CLOSURE:
                    ProtoRef(c, layout);
                    break;
                case LBC_CONSTANT_CLASS_SHAPE: {
                    (void)c.Varint();
                    const uint8_t privateProps = c.Byte(), privateMethods = c.Byte();
                    const uint32_t props = c.Varint(), methods = c.Varint();
                    if (props < privateProps || methods < privateMethods)
                        return false;
                    for (uint64_t names = uint64_t{props} - privateProps + methods - privateMethods; names && !c.failed; --names)
                        (void)c.Varint();
                    break;
                }
                default:
                    break;
                }
            }

            for (uint32_t children = c.Varint(); children && !c.failed; --children)
                ProtoRef(c, layout);
            (void)c.Varint(); // linedefined
            (void)c.Varint(); // debugname

            if (c.Byte()) {
                const uint8_t gap = c.Byte();
                if (gap >= 32 || code == 0)
                    return false;
                c.Skip(code);
                c.Skip((((size_t{code} - 1) >> gap) + 1) * 4);
            }
            if (c.Byte()) {
                for (uint32_t locals = c.Varint(); locals && !c.failed; --locals) {
                    (void)c.Varint();
                    (void)c.Varint();
                    (void)c.Varint();
                    c.Skip(1);
                }
                for (uint32_t upvalues = c.Varint(); upvalues && !c.failed; --upvalues)
                    (void)c.Varint();
            }
            if (version >= 11)
                for (uint32_t feedback = c.Varint(); feedback && !c.failed; --feedback) {
                    c.Skip(1);
                    (void)c.Varint();
                }
            if (version >= 12) {
                if (c.pos > end)
                    return false;
                c.Skip(end - c.pos);
            }
        }
        ProtoRef(c, layout);
        return !c.failed && !layout.instructions.empty();
    }

    static uint32_t Next(uint32_t &state) {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    }

    // Values that sit on a bound the lifter must check: register file size, code size, and the integer widths.
    static int32_t Pick(uint32_t &rng, std::initializer_list<int32_t> bounds) {
        static constexpr int32_t kEdges[] = {0, 1, -1, 2, 127, 128, 255, 256, 32767, -32768, 65535, 8388607, -8388608};
        switch (Next(rng) % 3) {
        case 0:
            return kEdges[Next(rng) % std::size(kEdges)];
        case 1:
            return bounds.begin()[Next(rng) % bounds.size()] + static_cast<int32_t>(Next(rng) % 3) - 1;
        default:
            return static_cast<int32_t>(Next(rng));
        }
    }

    static void MutateInstruction(uint8_t *data, const Layout &layout, uint32_t &rng) {
        const Instruction &target = layout.instructions[Next(rng) % layout.instructions.size()];
        uint8_t *word = data + target.offset;
        const int32_t stack = data[target.header];
        const int32_t forward = static_cast<int32_t>(target.protoSize - target.index - 1);
        const int32_t backward = -static_cast<int32_t>(target.index) - 2;
        switch (Next(rng) % 8) {
        case 0:
            word[0] = static_cast<uint8_t>(Next(rng) % (LOP__COUNT + 1));
            break;
        case 1:
        case 2:
            word[1 + Next(rng) % 3] = static_cast<uint8_t>(Pick(rng, {stack, stack - 1, 0}));
            break;
        case 3:
        case 4: {
            const auto d = static_cast<uint16_t>(Pick(rng, {forward, backward, static_cast<int32_t>(target.protoSize)}));
            word[2] = static_cast<uint8_t>(d);
            word[3] = static_cast<uint8_t>(d >> 8);
            break;
        }
        case 5: {
            const auto e = static_cast<uint32_t>(Pick(rng, {forward, backward}));
            word[1] = static_cast<uint8_t>(e);
            word[2] = static_cast<uint8_t>(e >> 8);
            word[3] = static_cast<uint8_t>(e >> 16);
            break;
        }
        case 6:
            std::memcpy(word, data + layout.instructions[Next(rng) % layout.instructions.size()].offset, 4);
            break;
        default: {
            uint8_t *other = data + layout.instructions[Next(rng) % layout.instructions.size()].offset;
            for (int i = 0; i < 4; ++i)
                std::swap(word[i], other[i]);
            break;
        }
        }
    }

    static void MutateStructure(uint8_t *data, const Layout &layout, uint32_t &rng) {
        if (!layout.protoRefs.empty() && Next(rng) % 2) {
            data[layout.protoRefs[Next(rng) % layout.protoRefs.size()]] = static_cast<uint8_t>(Next(rng) % (layout.headers.size() + 2));
            return;
        }
        const size_t header = layout.headers[Next(rng) % layout.headers.size()];
        data[header + Next(rng) % 4] = static_cast<uint8_t>(Pick(rng, {data[header], 0}));
    }
} // namespace FissionFuzzTarget

// The scanner must find every instruction the deserializer reads, or the mutator silently degrades to byte flips.
extern "C" int LLVMFuzzerInitialize(int *, char ***) {
    using namespace FissionFuzzTarget;
    const std::string bc = Luau::compile(
        "local t = {a = 1, 'x', vector.create(1, 2, 3)} local function f(...) local n = select('#', ...) return function() return t, n end end print(f(1)())", {2, 2}
    );
    const auto *bytes = reinterpret_cast<const uint8_t *>(bc.data());
    Layout layout;
    const auto deserialized = Deserializer{}.Deserialize(bc);
    bool ok = deserialized && Scan(bytes, bc.size(), layout);
    std::vector<size_t> expected;
    for (const auto &function : deserialized ? deserialized->functions : std::vector<DeserializedFunction>{})
        for (size_t i = 0; i < function.instructions.size(); ++i)
            expected.push_back(function.instructionOffset + i * 4);
    ok = ok && expected.size() == layout.instructions.size() && layout.protoRefs.size() >= 2;
    for (size_t i = 0; ok && i < expected.size(); ++i)
        ok = expected[i] == layout.instructions[i].offset;
    if (!ok) {
        std::fprintf(stderr, "FissionFuzzTarget: bytecode scanner disagrees with Deserializer; update Scan for the new format\n");
        std::abort();
    }
    return 0;
}

extern "C" size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t maxSize, unsigned int seed) {
    using namespace FissionFuzzTarget;
    uint32_t rng = seed | 1u;
    Layout layout;
    if (Next(rng) % 5 == 0 || !Scan(data, size, layout))
        return LLVMFuzzerMutate(data, size, maxSize);
    for (uint32_t edits = 1 + Next(rng) % 3; edits; --edits) {
        if (Next(rng) % 6 == 0)
            MutateStructure(data, layout, rng);
        else
            MutateInstruction(data, layout, rng);
    }
    return size;
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static constexpr std::array kFlags = {
        static_cast<DecompilerFlags>(0),
        DecompilerFlags::OptimizeIR | DecompilerFlags::InferTypes | DecompilerFlags::AutoNameVariables,
        DecompilerFlags::InferRobloxTypes | DecompilerFlags::RecoverInline | DecompilerFlags::CaptureAST | DecompilerFlags::CaptureCFGGraph,
        DecompilerFlags::FissionDebugNotes | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR,
    };
    const std::string bytecode(reinterpret_cast<const char *>(data), size);
    // on Windows a fault on the decompile thread kills libFuzzer's handler before it saves the input
    static const char *breadcrumb = std::getenv("FISSION_FUZZ_LAST");
    if (breadcrumb)
        if (std::FILE *file = std::fopen(breadcrumb, "wb")) {
            std::fwrite(data, 1, size, file);
            std::fclose(file);
        }
    // flags follow the bytes so a saved crash replays with the same pipeline options
    const DecompilerFlags flags = kFlags[std::hash<std::string>{}(bytecode) % kFlags.size()];
    Decompiler decompiler{};
    decompiler.SetDecompileBudget(std::chrono::seconds(5));
    (void)decompiler.DecompileVanillaBytecode(bytecode, flags);
    return 0;
}
