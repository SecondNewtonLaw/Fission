//
// Created by Dottik on 25/12/2026.
//
// Proves, program after program, that decompiling keeps what a program does. A program is named by the choices that made it, so a
// break is an ID to replay and nothing else has to be kept. Only what the prover leaves open is run. What was proven, where the ordered
// programs stand and the breaks not fixed yet lie in the output folder, so that a run goes on where the last one stopped.
#pragma once

#include "BytecodeProof.hpp"
#include "PatternEnumerator.hpp"
#include "ProgramShape.hpp"

#include <boost/unordered/unordered_flat_set.hpp>

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <format>
#include <fstream>
#include <functional>
#include <map>
#include <mutex>
#include <optional>
#include <random>
#include <set>
#include <string>
#include <string_view>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace fuzz {
    // `clh3-12r-0a31f`: what programs are made of and their size, how one is compiled and decompiled, its choices in base 36
    struct ProofId {
        PatternEnumerator::Grammar grammar;
        PatternSetting setting;
        std::vector<int> choices;

        std::string Name() const { return std::format("{}-{}-{}", grammar.Name(), setting.Letters(), Letters(choices)); }
        static std::string Letters(const std::vector<int> &choices) {
            std::string letters;
            for (const int choice : choices)
                letters += "0123456789abcdefghijklmnopqrstuvwxyz"[choice];
            return choices.empty() ? "0" : letters;
        }
        static std::optional<std::vector<int>> Choices(std::string_view letters) {
            std::vector<int> choices;
            for (const char digit : letters) {
                if (digit >= '0' && digit <= '9')
                    choices.push_back(digit - '0');
                else if (digit >= 'a' && digit <= 'z')
                    choices.push_back(digit - 'a' + 10);
                else
                    return std::nullopt;
            }
            return choices;
        }
        static std::optional<ProofId> Named(std::string_view name) {
            const auto first = name.find('-'), second = name.find('-', first + 1);
            if (first == std::string_view::npos || second == std::string_view::npos)
                return std::nullopt;
            const auto grammar = PatternEnumerator::Grammar::Named(name.substr(0, first));
            const auto setting = PatternSetting::Named(name.substr(first + 1, second - first - 1));
            auto choices = Choices(name.substr(second + 1));
            if (!grammar || !setting || !choices)
                return std::nullopt;
            return ProofId{*grammar, *setting, std::move(*choices)};
        }
    };

    struct ProofResult {
        enum Kind { Proven, Open, Broken } kind = Proven;
        std::string reason{}; // what the prover stops at, or the kind of break: one text for one cause as far as possible
        std::string detail{}; // where the runs part
        std::string output{};
        BytecodeProof::Verdict verdict{};
    };

    // Checks one program at a time.
    class ProofWorker {
      public:
        // false if the program does not compile
        bool Take(const std::string &source, int optimization, int debug) {
            m_optimization = optimization;
            m_runner.Commutes(optimization == 2);
            m_source = source;
            m_bytecode = CompilePattern(source, optimization, debug);
            m_original.reset();
            for (auto &level : m_levels)
                level.reset();
            m_runs.reset();
            m_worlds.clear();
            m_met.clear();
            return !m_bytecode.empty() && m_bytecode[0] != '\0';
        }
        const std::string &Bytecode() const { return m_bytecode; }
        // what decompiling it can depend on
        std::vector<size_t> Parts(int debug) {
            Read();
            return m_original ? ProgramParts::Of(*m_original, static_cast<size_t>(m_optimization * 3 + debug) * 16) : std::vector<size_t>{};
        }

        ProofResult Check(const PatternSetting &setting) {
            DecompilationResult result;
            try {
                result = Decompiler{}.DecompileVanillaBytecode(m_bytecode, setting.Flags());
            } catch (...) {
                return {ProofResult::Broken, "the decompiler threw"};
            }
            if (result.resultCode != DecompileResult::Success)
                return {ProofResult::Broken, "refused: " + WithoutNumbers(result.errorMessage), result.errorMessage, std::move(result.decompilationOutput)};
            auto [met, fresh] = m_met.try_emplace(std::move(result.decompilationOutput));
            if (fresh)
                met->second = CheckOutput(met->first);
            ProofResult checked = met->second;
            checked.output = met->first;
            return checked;
        }

      private:
        static std::string WithoutNumbers(std::string text) {
            std::erase_if(text, [](const char c) { return c >= '0' && c <= '9'; });
            return text;
        }

        void Read() {
            if (!m_original)
                m_original = Deserializer{}.Deserialize(m_bytecode);
        }

        // whether the output as -O1 compiles it, which inlines nothing, does what the source does compiled so or what the given program does
        bool AgreeBelow(const std::string &output) {
            const auto written = CompilePattern(output, 1, 1);
            const auto runs = m_runner.Run(written);
            const auto worlds = m_runner.Wander(written, 0, 120);
            const auto alike = [&](const std::string &program) {
                return !PatternRunner::Parting(m_runner.Run(program), runs) && !m_runner.Apart(program, written, m_runner.Wander(program, 0, 120), worlds);
            };
            return alike(CompilePattern(m_source, 1, 1)) || alike(m_bytecode);
        }

        ProofResult CheckOutput(const std::string &output) {
            std::string compiled = CompilePattern(output, m_optimization, 1);
            if (compiled.empty() || compiled[0] == '\0')
                return {ProofResult::Broken, "the output does not compile: " + WithoutNumbers(compiled.substr(compiled.empty() ? 0 : 1))};
            Read();
            // the output compiled at any level does what the program does
            BytecodeProof::Verdict verdict;
            std::array<std::string, 3> outputs;
            outputs[static_cast<size_t>(m_optimization)] = compiled;
            const auto compare = [&](const std::optional<DeserializedBytecode> &original, int level) {
                auto &bytecode = outputs[static_cast<size_t>(level)];
                if (bytecode.empty())
                    bytecode = CompilePattern(output, level, 1);
                const auto recompiled = Deserializer{}.Deserialize(bytecode);
                auto next = original && recompiled ? BytecodeProof::Compare(*original, *recompiled) : BytecodeProof::Verdict{false, "unreadable"};
                if (verdict.reason.empty() || next.proven)
                    verdict = std::move(next);
            };
            for (int turn = 0; turn < 3 && !verdict.proven; ++turn)
                compare(m_original, (m_optimization + turn) % 3);
            // now and then a proof is checked by a run as well
            if (verdict.proven && ++m_proofs % 32 != 0)
                return {ProofResult::Proven, {}, {}, {}, std::move(verdict)};
            // Or it says the same: compiled at a lower level both do. Where the compiler inlines a function, a caller's local is read after the
            // calls beside it, and it puts the number of `1 + a` last where `a` once held one: each program can get its own share of that.
            for (int level = m_optimization - 1; level >= 0 && !verdict.proven; --level) {
                auto &original = m_levels[static_cast<size_t>(level)];
                if (!original)
                    original = Deserializer{}.Deserialize(CompilePattern(m_source, level, 1));
                compare(original, level);
                if (verdict.proven)
                    return {ProofResult::Proven, {}, {}, {}, std::move(verdict)};
            }
            if (!m_runs)
                m_runs = m_runner.Run(m_bytecode);
            const auto compilersOwn = [&] { return !verdict.proven && m_optimization == 2 && AgreeBelow(output); };
            const auto onlyInlined = [&] { return ProofResult{ProofResult::Open, "inlined it differs: " + verdict.reason, {}, {}, verdict}; };
            if (const auto recompiled = Deserializer{}.Deserialize(compiled); m_original && recompiled)
                if (auto stray = BytecodeProof::Stray(*m_original, *recompiled))
                    return {ProofResult::Broken, "names a global the program does not", std::move(*stray), {}, verdict};
            if (auto parting = PatternRunner::Parting(*m_runs, m_runner.Run(compiled)))
                return compilersOwn() ? onlyInlined()
                                      : ProofResult{
                                            ProofResult::Broken,
                                            verdict.proven ? "PROVEN THE SAME, yet it runs differently" : "runs differently: " + verdict.reason,
                                            std::move(*parting),
                                            {},
                                            verdict
                                        };
            const int worlds = verdict.proven ? 6 : 60;
            if (std::ssize(m_worlds) < worlds)
                std::ranges::copy(m_runner.Wander(m_bytecode, m_worlds.size(), worlds - static_cast<int>(m_worlds.size())), std::back_inserter(m_worlds));
            if (auto parting = m_runner.Apart(m_bytecode, compiled, m_worlds, m_runner.Wander(compiled, 0, worlds)))
                return compilersOwn() ? onlyInlined()
                                      : ProofResult{
                                            ProofResult::Broken,
                                            verdict.proven ? "PROVEN THE SAME, yet it does something else in some world"
                                                           : "does something else in some world: " + verdict.reason,
                                            std::move(*parting),
                                            {},
                                            verdict
                                        };
            return {verdict.proven ? ProofResult::Proven : ProofResult::Open, verdict.reason, {}, {}, verdict};
        }

        PatternRunner m_runner;
        int m_optimization = 0;
        std::string m_source, m_bytecode;
        std::optional<DeserializedBytecode> m_original;
        std::array<std::optional<DeserializedBytecode>, 3> m_levels; // the source compiled at each
        std::optional<std::vector<PatternRunner::Outcome>> m_runs;
        std::vector<PatternRunner::Outcome> m_worlds;
        std::unordered_map<std::string, ProofResult> m_met; // by output: many settings give the same one
        long m_proofs = 0;
    };

    // Proves a program against itself with one choice changed. Both, if that says they do the same though runs tell them apart.
    inline std::optional<std::string> Doubt(const PatternEnumerator::Grammar &grammar, std::mt19937_64 &random) {
        const auto program = PatternEnumerator::Random(grammar, random);
        auto choices = program.choices;
        if (choices.empty())
            return std::nullopt;
        if (int &choice = choices[random() % choices.size()]; random() % 2 == 0 && choice > 0)
            --choice;
        else
            choice += 1 + static_cast<int>(random() % 3);
        const auto changed = PatternEnumerator::Written(grammar, choices);
        const int optimization = static_cast<int>(random() % 3);
        const std::array bytecodes{CompilePattern(program.source, optimization, 1), CompilePattern(changed.source, optimization, 1)};
        if (bytecodes[0] == bytecodes[1] || std::ranges::any_of(bytecodes, [](const std::string &bytecode) { return bytecode.empty() || bytecode[0] == '\0'; }))
            return std::nullopt;
        const std::array chunks{Deserializer{}.Deserialize(bytecodes[0]), Deserializer{}.Deserialize(bytecodes[1])};
        if (!chunks[0] || !chunks[1] || !BytecodeProof::Compare(*chunks[0], *chunks[1]).proven)
            return std::nullopt;
        PatternRunner runner;
        auto parting = PatternRunner::Parting(runner.Run(bytecodes[0]), runner.Run(bytecodes[1]));
        if (!parting)
            parting = runner.Apart(bytecodes[0], bytecodes[1], runner.Wander(bytecodes[0], 0, 40), runner.Wander(bytecodes[1], 0, 40));
        if (!parting)
            return std::nullopt;
        return std::format("-- proven the same at -O{}, yet they part: {}\n{}-- against\n{}", optimization, *parting, program.source, changed.source);
    }

    // The smallest program found that still has the result of `id`.
    inline ProofId Shrunk(ProofId id, const ProofResult &result, ProofWorker &worker) {
        const auto keeps = [&](const PatternEnumerator::Program &program) {
            if (!worker.Take(program.source, id.setting.optimization, id.setting.debug))
                return false;
            const auto now = worker.Check(id.setting);
            return now.kind == result.kind && now.reason == result.reason;
        };
        const auto attempt = [&](std::vector<int> choices, int size) {
            PatternEnumerator::Grammar grammar = id.grammar;
            grammar.size = size;
            const auto program = PatternEnumerator::Written(grammar, choices);
            const auto weight = [](int statements, const std::vector<int> &picks) { return std::tuple{picks.size(), statements, picks}; };
            if (weight(size, program.choices) >= weight(id.grammar.size, id.choices) || !keeps(program))
                return false;
            id.grammar = grammar;
            id.choices = program.choices;
            return true;
        };
        for (bool smaller = true; smaller;) {
            smaller = false;
            for (int size = 1; size < id.grammar.size; ++size)
                if (attempt(id.choices, size)) {
                    smaller = true;
                    break;
                }
            for (size_t length = (std::max)(id.choices.size() / 2, size_t{1}); length > 0; length = length > 4 ? length / 2 : length - 1)
                for (size_t at = 0; at + length <= id.choices.size();) {
                    auto fewer = id.choices;
                    fewer.erase(fewer.begin() + static_cast<std::ptrdiff_t>(at), fewer.begin() + static_cast<std::ptrdiff_t>(at + length));
                    if (attempt(std::move(fewer), id.grammar.size))
                        smaller = true;
                    else
                        at += (std::max)(length / 4, size_t{1});
                }
            for (size_t at = 0; at < id.choices.size(); ++at)
                for (int choice = 0; at < id.choices.size() && choice < id.choices[at]; ++choice) {
                    auto simpler = id.choices;
                    simpler[at] = choice;
                    if (attempt(std::move(simpler), id.grammar.size)) {
                        smaller = true;
                        break;
                    }
                }
        }
        return id;
    }

    class ProofCampaign {
      public:
        struct Options {
            PatternEnumerator::Grammar grammar{.size = 2}; // every program is taken in order of size: up to this one, or on and on
            bool goesOn = true;                            // with larger ones and random ones, until stopped
            bool untilBreak = false;                       // or until something new breaks
            int threads = 1;
            double minutes = 0;
            std::filesystem::path out;
            std::string build; // tells one build from another: what an older one proved is proven anew
        };

        // `inFlight` is told what each thread works on, for when the process dies of it
        ProofCampaign(Options options, std::function<void(int, const std::string &)> inFlight)
            : m_options(std::move(options)), m_inFlight(std::move(inFlight)), m_every(Ordered(0)), m_seen(64), m_parts(64) {}

        // asks a run to finish what it works on, save and end
        static void Pause() { s_paused = true; }

        // how many causes break
        long Run() {
            std::filesystem::create_directories(m_options.out / "open");
            Load();
            std::vector<std::thread> threads;
            for (int thread = 0; thread < m_options.threads; ++thread)
                threads.emplace_back([this, thread] { Work(thread); });
            {
                std::unique_lock held{m_lock};
                for (int second = 1; !m_finished.wait_for(held, std::chrono::seconds(1), [&] { return m_ended == m_options.threads; }); ++second) {
                    if (s_paused || std::filesystem::exists(m_options.out / "stop") || (m_options.minutes > 0 && Seconds() > m_options.minutes * 60))
                        m_stop = true;
                    if (second % 10 == 0) {
                        Report();
                        Save();
                    }
                }
            }
            for (auto &thread : threads)
                thread.join();
            Report();
            Save();
            for (size_t level = 0; level < m_levels.size(); ++level)
                std::printf("  -O%zu: %ld of %ld proven\n", level, m_levels[level][1].load(), m_levels[level][0].load());
            std::vector<std::pair<long, std::string>> most;
            for (const auto &[reason, open] : m_open)
                most.emplace_back(open.first, std::format("{}  e.g. {}", reason, open.second));
            std::ranges::sort(most, std::greater{});
            for (size_t at = 0; at < most.size() && at < 40; ++at)
                std::printf("  %8ld open: %s\n", most[at].first, most[at].second.c_str());
            if (m_missed > 0)
                std::printf("  %ld broke though their parts are proven\n", m_missed.load());
            if (m_doubts > 0)
                std::printf("  %ld pairs of different programs taken for the same: doubt-*.luau\n", m_doubts.load());
            for (const auto &[cause, broken] : m_broken)
                std::printf("  BREAK %s  %s\n%s\n", broken.name.c_str(), broken.reason.c_str(), cause.c_str());
            if (m_stop)
                std::printf("[prove] paused; the same command goes on from here\n");
            std::fflush(stdout);
            return static_cast<long>(m_broken.size());
        }

      private:
        using Program = PatternEnumerator::Program;
        static constexpr int kGrammar = 1; // raised when an ID no longer stands for the program it did

        struct Batch {
            long number = 0;
            std::vector<Program> programs;
        };
        struct Broken {
            std::string name, reason;
        };

        double Seconds() const { return std::chrono::duration<double>(std::chrono::steady_clock::now() - m_started).count(); }

        // the grammars whose programs are taken in order: for each size, statements, then operations of one block, then blocks
        PatternEnumerator::Grammar Ordered(size_t at) const {
            auto grammar = m_options.grammar;
            grammar.size = static_cast<int>(at / 3) + 1;
            grammar.straight = at % 3 == 1;
            grammar.blocks = at % 3 == 2;
            return grammar;
        }

        // the state of the last run in this folder
        void Load() {
            std::ifstream state(m_options.out / "state.txt");
            std::string line, build;
            std::vector<std::string> broken;
            while (std::getline(state, line)) {
                const size_t space = line.find(' ');
                const std::string key = line.substr(0, space), value = space == std::string::npos ? "" : line.substr(space + 1);
                if (key == "grammar" && value != std::to_string(kGrammar)) {
                    std::printf("[prove] the IDs in %s stand for other programs now: starting anew\n", m_options.out.string().c_str());
                    for (const char *file : {"corpus.txt", "parts.bin"})
                        std::filesystem::rename(m_options.out / file, m_options.out / (std::string{file} + ".old"));
                    return;
                }
                if (key == "build")
                    build = value;
                else if (key == "again")
                    m_againAt = std::stoul(value);
                else if (key == "broken")
                    broken.push_back(value);
                else if (key == "order") {
                    const size_t second = value.find(' ');
                    const auto grammar = PatternEnumerator::Grammar::Named(value.substr(0, second));
                    const auto place = ProofId::Choices(value.substr(second + 1));
                    for (size_t at = 0; grammar && place && at < static_cast<size_t>(grammar->size) * 3; ++at)
                        if (Ordered(at).Name() == grammar->Name()) {
                            m_at = at;
                            m_every = PatternEnumerator{Ordered(at), *place};
                        }
                }
            }
            if (std::ifstream corpus(m_options.out / "corpus.txt"); corpus)
                while (std::getline(corpus, line))
                    m_again.push_back(line);
            if (std::ifstream parts(m_options.out / "parts.bin", std::ios::binary); parts)
                for (uint64_t part = 0; parts.read(reinterpret_cast<char *>(&part), sizeof part);)
                    Insert(m_parts, part);
            if (build != m_options.build)
                m_againAt = 0;
            if (!build.empty())
                std::printf(
                    "[prove] going on at %s %s; %zu programs known, %zu to prove anew\n", Ordered(m_at).Name().c_str(),
                    ProofId::Letters(m_every.Place()).c_str(), m_again.size(), m_again.size() - (std::min)(m_againAt, m_again.size())
                );
            ProofWorker worker;
            for (const auto &entry : broken) {
                const auto name = entry.substr(0, entry.find(' '));
                const auto id = ProofId::Named(name);
                if (!id)
                    continue;
                const auto source = PatternEnumerator::Written(id->grammar, id->choices).source;
                if (!worker.Take(source, id->setting.optimization, id->setting.debug))
                    continue;
                const auto now = worker.Check(id->setting);
                std::printf("[prove] %s: %s\n", name.c_str(), now.kind == ProofResult::Broken ? ("still " + now.reason).c_str() : "fixed");
                if (now.kind == ProofResult::Broken)
                    m_broken[source + "\n" + now.reason] = {name, now.reason};
            }
            std::fflush(stdout);
        }

        // under the lock; what a crash between two of these loses is done again
        void Save() {
            {
                std::ofstream corpus(m_options.out / "corpus.txt", std::ios::app);
                for (const auto &name : std::exchange(m_newPrograms, {}))
                    corpus << name << '\n';
            }
            {
                std::ofstream parts(m_options.out / "parts.bin", std::ios::app | std::ios::binary);
                for (const uint64_t part : std::exchange(m_newHashes, {}))
                    parts.write(reinterpret_cast<const char *>(&part), sizeof part);
            }
            const auto fresh = m_options.out / "state.new";
            {
                std::ofstream state(fresh);
                const auto [at, place] = m_taken.empty() ? std::pair{m_at, m_every.Place()} : m_taken.begin()->second;
                state << "grammar " << kGrammar << "\nbuild " << m_options.build << "\norder " << Ordered(at).Name() << ' ' << ProofId::Letters(place)
                      << "\nagain " << (m_takenAgain.empty() ? m_againAt : *m_takenAgain.begin()) << '\n';
                for (const auto &[cause, broken] : m_broken)
                    state << "broken " << broken.name << "  " << broken.reason << '\n';
            }
            std::filesystem::rename(fresh, m_options.out / "state.txt");
        }

        // under the lock
        void Report() {
            const long checked = m_checked, proven = m_proven;
            const long parts = m_newParts, before = std::exchange(m_partsBefore, parts);
            const std::string again = m_againAt < m_again.size() ? std::format("; {} of {} known ones proven anew", m_againAt, m_again.size()) : "";
            std::printf(
                "[prove] %5.0f s  %s%s; %ld programs (%ld random), %ld versions put together from proven parts; %ld new parts (+%ld); %ld decompilations "
                "(%.0f/s), %.3f%% proven, %zu reasons open, %ld broken, %zu causes\n",
                Seconds(), Ordered(m_at).Name().c_str(), again.c_str(), m_programs.load(), m_random.load(), m_passed.load(), parts, parts - before, checked,
                static_cast<double>(checked) / Seconds(), checked ? 100.0 * static_cast<double>(proven) / static_cast<double>(checked) : 0.0, m_open.size(),
                m_breaks.load(), m_broken.size()
            );
            std::fflush(stdout);
        }

        // the next programs of the ones to be taken in order
        Batch InOrder() {
            const std::scoped_lock held{m_lock};
            Batch batch{++m_batches, {}};
            const std::pair start{m_at, m_every.Place()};
            while (batch.programs.size() < 64) {
                if (auto program = m_every.Next()) {
                    batch.programs.push_back(std::move(*program));
                    continue;
                }
                if (!m_options.goesOn && Ordered(m_at + 1).size > m_options.grammar.size)
                    break;
                m_every = PatternEnumerator{Ordered(++m_at)};
            }
            if (!batch.programs.empty())
                m_taken.emplace(batch.number, start);
            return batch;
        }

        // proves some of what an older build proved
        bool ProveAnew(ProofWorker &worker, int thread) {
            size_t from = 0, to = 0;
            {
                const std::scoped_lock held{m_lock};
                if (m_againAt >= m_again.size())
                    return false;
                from = m_againAt;
                to = m_againAt = (std::min)(from + 64, m_again.size());
                m_takenAgain.insert(from);
            }
            for (size_t at = from; at < to && !m_stop; ++at)
                if (const auto id = ProofId::Named(m_again[at]))
                    CheckLevel(PatternEnumerator::Written(id->grammar, id->choices), id->setting.optimization, id->setting.debug, worker, thread, true);
            if (!m_stop) {
                const std::scoped_lock held{m_lock};
                m_takenAgain.erase(from);
            }
            return true;
        }

        void Work(int thread) {
            ProofWorker worker;
            std::random_device device;
            std::mt19937_64 random{(static_cast<uint64_t>(device()) << 32) ^ device()};
            const auto all = PatternEnumerator::Grammar{0, true, true, true, true, true};
            for (long turn = 0; !m_stop; ++turn) {
                if (turn % 2 == 0 && ProveAnew(worker, thread))
                    continue;
                Batch batch;
                if (!m_options.goesOn || turn % 4 < 2) {
                    batch = InOrder();
                    if (batch.programs.empty())
                        break;
                }
                for (int at = 0; batch.number == 0 && at < 64; ++at) {
                    auto grammar = random() % 3 == 0 ? m_options.grammar : all;
                    grammar.deep = random() % 3 == 0;
                    grammar.nested = random() % 3 == 0;
                    grammar.lists = random() % 3 == 0;
                    grammar.objects = random() % 4 == 0;
                    const auto kind = random() % 4;
                    grammar.blocks = kind == 0;
                    grammar.straight = kind == 1;
                    grammar.size = 3 + static_cast<int>(random() % (grammar.blocks || grammar.straight ? 8 : 30));
                    batch.programs.push_back(PatternEnumerator::Random(grammar, random));
                    ++m_random;
                }
                for (int at = 0; at < 8 && !m_stop; ++at)
                    if (const auto doubt = Doubt(batch.programs[random() % batch.programs.size()].grammar, random)) {
                        ++m_doubts;
                        std::ofstream{m_options.out / std::format("doubt-{:x}.luau", std::hash<std::string>{}(*doubt)), std::ios::binary} << *doubt;
                    }
                for (const auto &program : batch.programs) {
                    ++m_programs;
                    for (int level = 0; level < 9 && !m_stop; ++level)
                        CheckLevel(program, level / 3, level % 3, worker, thread, false);
                }
                if (!m_stop) {
                    const std::scoped_lock held{m_lock};
                    m_taken.erase(batch.number);
                }
            }
            m_inFlight(thread, {});
            const std::scoped_lock held{m_lock};
            ++m_ended;
            m_finished.notify_all();
        }

        // one program compiled one way; `again` if that was proven once
        void CheckLevel(const Program &program, int optimization, int debug, ProofWorker &worker, int thread, bool again) {
            static const auto settings = PatternSettings();
            if (!worker.Take(program.source, optimization, debug) || (!again && !Insert(m_seen, std::hash<std::string>{}(worker.Bytecode()))))
                return;
            // now and then one is taken all the same: should it break, blocks act on each other in a way the parts do not tell
            const auto parts = worker.Parts(debug);
            const bool known = !parts.empty() && std::ranges::all_of(parts, [&](const size_t part) { return Has(m_parts, part); });
            if (known && !again && ++m_passed % 50 != 0)
                return;
            std::vector<std::pair<ProofId, ProofResult>> found;
            for (const auto &setting : settings) {
                if (setting.optimization != optimization || setting.debug != debug)
                    continue;
                const ProofId id{program.grammar, setting, program.choices};
                m_inFlight(thread, id.Name());
                auto result = worker.Check(setting);
                ++m_checked;
                ++m_levels[static_cast<size_t>(optimization)][0];
                if (result.kind == ProofResult::Proven) {
                    ++m_proven;
                    ++m_levels[static_cast<size_t>(optimization)][1];
                } else {
                    found.emplace_back(id, std::move(result));
                }
            }
            if (found.empty()) {
                std::vector<uint64_t> fresh;
                for (const size_t part : parts)
                    if (Insert(m_parts, part))
                        fresh.push_back(part);
                m_newParts += static_cast<long>(fresh.size());
                if (!fresh.empty()) {
                    const std::scoped_lock held{m_lock};
                    m_newPrograms.push_back(ProofId{program.grammar, {optimization, debug, true, false}, program.choices}.Name());
                    m_newHashes.insert(m_newHashes.end(), fresh.begin(), fresh.end());
                }
            }
            // shrinking takes the worker to other programs
            for (const auto &[id, result] : found) {
                if (known && result.kind == ProofResult::Broken) {
                    std::printf("[prove] %s breaks, though %s\n", id.Name().c_str(), again ? "it did not before" : "its parts are proven");
                    m_missed += !again;
                }
                Note(id, result, worker);
            }
        }

        void Note(const ProofId &id, const ProofResult &result, ProofWorker &worker) {
            const bool broken = result.kind == ProofResult::Broken;
            m_breaks += broken;
            {
                // a cause met often is looked into less and less often
                const std::scoped_lock held{m_lock};
                const auto met = static_cast<unsigned long>(++m_met[result.reason]);
                if (!broken)
                    ++m_open[result.reason].first;
                if (met > (broken ? 8u : 1u) && (!broken || !std::has_single_bit(met)))
                    return;
            }
            const ProofId small = Shrunk(id, result, worker);
            const auto source = PatternEnumerator::Written(small.grammar, small.choices).source;
            worker.Take(source, small.setting.optimization, small.setting.debug);
            const auto now = worker.Check(small.setting);
            const std::string name = small.Name();
            const std::scoped_lock held{m_lock};
            if (broken) {
                if (!m_broken.try_emplace(source + "\n" + result.reason, Broken{name, result.reason}).second)
                    return;
                std::printf("[prove] BREAK %s  %s\n", name.c_str(), result.reason.c_str());
                std::fflush(stdout);
                std::ofstream(m_options.out / "breaks.txt", std::ios::app) << name << "  " << result.reason << '\n';
                m_stop = m_stop || m_options.untilBreak;
            } else {
                m_open[result.reason].second = name;
            }
            std::ofstream(m_options.out / (broken ? name + ".luau" : "open/" + name + ".luau"), std::ios::binary)
                << std::format("-- {}\n-- {}\n-- {}: {}\n{}\n--[==[\n{}\n]==]\n", name, small.setting.Name(), result.reason, now.detail, source, now.output);
        }

        struct Seen {
            std::mutex lock;
            boost::unordered_flat_set<size_t> hashes;
        };
        static bool Insert(std::vector<Seen> &shards, size_t hash) {
            auto &shard = shards[(hash >> 7) % shards.size()];
            const std::scoped_lock held{shard.lock};
            if (shard.hashes.size() > 2'000'000)
                shard.hashes.clear();
            return shard.hashes.insert(hash).second;
        }
        static bool Has(std::vector<Seen> &shards, size_t hash) {
            auto &shard = shards[(hash >> 7) % shards.size()];
            const std::scoped_lock held{shard.lock};
            return shard.hashes.contains(hash);
        }

        static inline std::atomic<bool> s_paused{false};

        Options m_options;
        std::function<void(int, const std::string &)> m_inFlight;
        const std::chrono::steady_clock::time_point m_started = std::chrono::steady_clock::now();
        std::atomic<bool> m_stop{false};
        std::atomic<long> m_programs{0}, m_random{0}, m_checked{0}, m_proven{0}, m_breaks{0}, m_passed{0}, m_newParts{0}, m_missed{0}, m_doubts{0};
        long m_partsBefore = 0;
        std::array<std::array<std::atomic<long>, 2>, 3> m_levels{}; // decompilations, those proven
        std::mutex m_lock;
        std::condition_variable m_finished;
        int m_ended = 0;
        size_t m_at = 0;           // which grammar's programs are taken in order
        PatternEnumerator m_every; // and which of them is next
        long m_batches = 0;
        std::map<long, std::pair<size_t, std::vector<int>>> m_taken; // where each batch not finished yet starts
        std::vector<std::string> m_again;                            // programs whose parts were proven by an earlier run
        size_t m_againAt = 0;
        std::set<size_t> m_takenAgain;
        std::vector<std::string> m_newPrograms; // not saved yet
        std::vector<uint64_t> m_newHashes;
        std::vector<Seen> m_seen, m_parts;
        std::map<std::string, long> m_met;
        std::map<std::string, Broken> m_broken;                     // by program and reason
        std::map<std::string, std::pair<long, std::string>> m_open; // how many, and the smallest program of the first
    };

    // Decompiles one source every way and says what is proven of each output; how many outputs are not
    inline int ProveSource(const std::string &source) {
        struct Met {
            ProofResult result;
            std::vector<std::string> settings;
        };
        std::vector<Met> outputs;
        ProofWorker worker;
        for (const auto &setting : PatternSettings()) {
            if (!worker.Take(source, setting.optimization, setting.debug)) {
                std::printf("the source does not compile%s\n", worker.Bytecode().empty() ? "" : worker.Bytecode().c_str() + 1);
                return 1;
            }
            auto result = worker.Check(setting);
            const auto same = std::ranges::find_if(outputs, [&](const Met &met) {
                return met.result.kind == result.kind && met.result.reason == result.reason &&
                       (result.kind == ProofResult::Proven || met.result.output == result.output);
            });
            if (same != outputs.end())
                same->settings.push_back(setting.Name());
            else
                outputs.push_back({std::move(result), {setting.Name()}});
        }
        int left = 0;
        for (const auto &[result, settings] : outputs) {
            const bool proven = result.kind == ProofResult::Proven;
            left += !proven;
            std::printf("%s", proven ? "PROVEN" : result.kind == ProofResult::Open ? "OPEN" : "BROKEN");
            if (!proven)
                std::printf(": %s %s", result.reason.c_str(), result.detail.c_str());
            for (const auto &setting : settings)
                std::printf("%s%s", &setting == &settings.front() ? "\n  at " : ", ", setting.c_str());
            std::printf("\n%s", proven ? "" : (result.output + "\n").c_str());
        }
        return left;
    }

    // Says whether two chunks' functions do the same; 0 if proven, 1 if not, 2 if a run tells them apart
    inline int ProvePair(const std::string &first, const std::string &second, int optimization) {
        const std::array bytecodes{CompilePattern(first, optimization, 1), CompilePattern(second, optimization, 1)};
        std::array<std::optional<DeserializedBytecode>, 2> chunks;
        for (size_t at = 0; at < 2; ++at) {
            if (bytecodes[at].empty() || bytecodes[at][0] == '\0') {
                std::printf("source %zu does not compile%s\n", at + 1, bytecodes[at].c_str() + !bytecodes[at].empty());
                return 3;
            }
            chunks[at] = Deserializer{}.Deserialize(bytecodes[at]);
        }
        if (!chunks[0] || !chunks[1])
            return 3;
        const auto verdict = BytecodeProof::Compare(*chunks[0], *chunks[1]);
        std::printf("%s%s\n", verdict.proven ? "PROVEN the same" : "NOT proven: ", verdict.reason.c_str());
        PatternRunner runner;
        const auto runs = runner.Run(bytecodes[0]);
        const auto parting = PatternRunner::Parting(runs, runner.Run(bytecodes[1]));
        std::printf("runs: %s\n", parting ? parting->c_str() : runs.empty() ? "neither chunk gives a function" : "agree on three inputs");
        const auto apart = runner.Apart(bytecodes[0], bytecodes[1], runner.Wander(bytecodes[0], 0, 300), runner.Wander(bytecodes[1], 0, 300));
        std::printf("worlds: %s\n", apart ? apart->c_str() : "agree on 300");
        return parting || apart ? 2 : verdict.proven ? 0 : 1;
    }

    // Says of every function of a compiled chunk, Roblox's encoding or not, whether the one the source gives does the same; how many are not proven
    inline int ProveChunk(const std::string &bytecode, const std::string &source, int optimization) {
        auto original = Deserializer{}.Deserialize(bytecode);
        if (!original || !original->lpMainFunction || original->lpMainFunction->instructions.empty()) {
            std::printf("the chunk cannot be read\n");
            return -1;
        }
        const bool encoded = original->lpMainFunction->instructions.front().GetOpCode() != LOP_PREPVARARGS;
        if (encoded)
            for (auto &function : original->functions)
                for (size_t at = 0; at < function.instructions.size();) {
                    auto &word = function.instructions[at];
                    word.instruction = Fission::RobloxClientDecoder{}.DecodeInstruction(word.instruction);
                    at += static_cast<size_t>((std::max)(word.GetOpCodeSize(), 1));
                }
        Luau::CompileOptions options{};
        options.optimizationLevel = optimization;
        options.debugLevel = 1;
        if (encoded)
            options.vectorLib = "Vector3", options.vectorCtor = "new", options.vectorType = "Vector3";
        const auto written = Luau::compile(source, options);
        const auto output = written.empty() || written[0] == '\0' ? std::nullopt : Deserializer{}.Deserialize(written);
        if (!output) {
            std::printf("the source does not compile%s\n", written.c_str() + !written.empty());
            return -1;
        }
        if (const auto stray = BytecodeProof::Stray(*original, *output))
            std::printf("STRAY: the source %s\n", stray->c_str());
        const auto pairs = BytecodeProof::Each(*original, *output);
        std::map<std::string, int> reasons;
        int proven = 0, alone = 0;
        for (const auto &[functions, verdict, unknown] : pairs) {
            proven += verdict.proven;
            alone += verdict.proven && unknown;
            if (verdict.proven)
                continue;
            ++reasons[verdict.reason];
            std::printf(
                "OPEN f%u f%u at f%u:%d f%u:%d: %s (%zu/%zu words)%s\n", functions[0]->bytecodeId, functions[1]->bytecodeId, verdict.functions[0],
                verdict.at[0], verdict.functions[1], verdict.at[1], verdict.reason.c_str(), functions[0]->instructions.size(),
                functions[1]->instructions.size(), unknown ? " alone" : ""
            );
        }
        for (const auto &[reason, count] : reasons)
            std::printf("%6d %s\n", count, reason.c_str());
        std::printf(
            "functions: %zu and %zu, %zu paired; %d proven the same (%d of them whatever they take along)\n", original->functions.size(),
            output->functions.size(), pairs.size(), proven, alone
        );
        return static_cast<int>(pairs.size()) - proven;
    }

    // Prints all there is to see about one ID; false if there is no such ID.
    inline bool ReplayProof(std::string_view name) {
        const auto id = ProofId::Named(name);
        if (!id)
            return false;
        const auto program = PatternEnumerator::Written(id->grammar, id->choices);
        std::printf("-- %s: %s\n%s\n", ProofId{id->grammar, id->setting, program.choices}.Name().c_str(), id->setting.Name().c_str(), program.source.c_str());
        ProofWorker worker;
        if (!worker.Take(program.source, id->setting.optimization, id->setting.debug)) {
            std::printf("-- does not compile\n");
            return true;
        }
        const auto result = worker.Check(id->setting);
        std::printf("-- decompiled\n%s\n", result.output.c_str());
        // the functions of a chunk in the order their IR is printed in
        const auto numbered = [](const std::string &bytecode) {
            std::vector<uint32_t> numbers;
            if (const auto chunk = Deserializer{}.Deserialize(bytecode); chunk && chunk->lpMainFunction) {
                std::vector<const DeserializedFunction *> left{chunk->lpMainFunction};
                while (!left.empty()) {
                    const auto *function = left.back();
                    left.pop_back();
                    numbers.push_back(function->bytecodeId);
                    left.insert(left.end(), function->subfunctions.rbegin(), function->subfunctions.rend());
                }
            }
            return numbers;
        };
        const auto print = [&](const char *title, const std::string &bytecode, size_t which) {
            const auto ir = Decompiler{}.DecompileVanillaBytecode(bytecode, id->setting.Flags() & ~DecompilerFlags::OmitIR).irOutput;
            const auto numbers = numbered(bytecode);
            const std::string parts = std::format("_{}: ", result.verdict.at[which]);
            std::printf("-- FIR of %s\n", title);
            size_t functions = 0;
            for (size_t from = 0; from < ir.size();) {
                const size_t end = (std::min)(ir.find('\n', from), ir.size());
                const std::string line = ir.substr(from, end - from);
                from = end + 1;
                functions += line.contains("/* Function Name: ");
                const size_t text = line.find_first_not_of(' ');
                const bool here = result.kind != ProofResult::Proven && functions > 0 && functions <= numbers.size() &&
                                  numbers[functions - 1] == result.verdict.functions[which] && text != std::string::npos &&
                                  line.compare(text, parts.size(), parts) == 0;
                std::printf("%s%s\n", here ? ">>>" : "   ", line.c_str());
            }
        };
        print("the program", worker.Bytecode(), 0);
        print("the output", CompilePattern(result.output, id->setting.optimization, 1), 1);
        std::printf(
            "-- %s%s%s\n",
            result.kind == ProofResult::Proven ? "proven the same"
            : result.kind == ProofResult::Open ? "open, its runs agree: "
                                               : "BROKEN: ",
            result.reason.c_str(), result.detail.empty() ? "" : (", " + result.detail).c_str()
        );
        return true;
    }
} // namespace fuzz
