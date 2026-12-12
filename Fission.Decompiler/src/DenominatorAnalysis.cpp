#include "DenominatorAnalysis.hpp"
#include "SafetyGuard.hpp"

struct DominatorTree {
    std::vector<int> vertex; // dfs number -> block index
    std::vector<int> idom;   // dfs number -> dfs number of the immediate dominator
    int reached = 0;
};

static DominatorTree BuildDominatorTree(const AnalyzedFunction &func) {
    const auto &blocks = func.basicBlocks;

    uint32_t maxId = 0;
    for (const auto &block : blocks)
        maxId = std::max(maxId, block.dwBlockId);
    std::vector<int> idToIdx(static_cast<size_t>(maxId) + 1, -1);
    for (int i = 0; i < (int)blocks.size(); i++)
        idToIdx[blocks[i].dwBlockId] = i;
    const auto indexOf = [&](uint32_t id) { return id < idToIdx.size() ? idToIdx[id] : -1; };

    int32_t entryId = blocks[0].dwBlockId;

    const int Nmax = blocks.size();

    std::vector<int> dfsParent(Nmax, -1);
    std::vector<int> vertex(Nmax, -1);
    std::vector<int> parent(Nmax, -1);
    std::vector<int> semi(Nmax);
    std::vector<int> idom(Nmax, -1);
    std::vector<int> ancestor(Nmax, -1);
    std::vector<int> best(Nmax, -1);
    std::vector<std::vector<int>> bucket(Nmax);

    std::vector<int> dfsNumber(Nmax, -1);
    int dfsTime = 0;
    std::vector<int> chainScratch;

    // recursion overflows the stack on CFGs with hundreds of blocks; walk with an explicit stack.
    {
        struct Frame {
            int idx;
            size_t succIdx;
        };
        std::vector<Frame> stack;
        auto enter = [&](int idx, int parentIdx) {
            dfsNumber[idx] = dfsTime;
            vertex[dfsTime] = idx;
            semi[dfsTime] = dfsTime;
            best[dfsTime] = dfsTime;
            ancestor[dfsTime] = -1;
            dfsTime++;
            if (parentIdx != -1)
                parent[idx] = parentIdx;
            stack.push_back({idx, 0});
        };
        enter(indexOf(entryId), -1);
        while (!stack.empty()) {
            auto &top = stack.back();
            const auto &succs = blocks[top.idx].successors;
            bool descended = false;
            while (top.succIdx < succs.size()) {
                const int w = indexOf(succs[top.succIdx++]);
                if (w == -1)
                    continue;
                if (dfsNumber[w] == -1) {
                    int parentIdx = top.idx;
                    enter(w, parentIdx);
                    descended = true;
                    break;
                }
            }
            if (!descended)
                stack.pop_back();
        }
    }

    const int N = dfsTime;

    auto compress = [&](int v) {
        // Iterative path compression: the recursive formulation overflows the native stack on
        // long ancestor chains (tens of thousands of blocks from generated straight-line code
        // reach this through debug-local resolution, the only caller of AnalyzeDenominators).
        // Descend collecting frames, then unwind deepest-first, reading the same values the
        // recursion would observe after each nested call returns.
        if (v < 0 || v >= Nmax || ancestor[v] == -1)
            return;
        chainScratch.clear();
        int cur = v;
        while (cur >= 0 && cur < Nmax) {
            const int a = ancestor[cur];
            if (a < 0 || a >= Nmax || ancestor[a] == -1)
                break;
            chainScratch.push_back(cur);
            cur = a;
        }
        for (auto it = chainScratch.rbegin(); it != chainScratch.rend(); ++it) {
            const int node = *it;
            const int a = ancestor[node];
            if (a < 0 || a >= Nmax)
                continue;
            if (semi[best[a]] < semi[best[node]])
                best[node] = best[a];
            ancestor[node] = ancestor[a];
        }
    };

    auto eval = [&](int v) {
        if (ancestor[v] == -1)
            return v;
        compress(v);
        return best[v];
    };

    auto link = [&](int v, int w) { ancestor[w] = v; };

    // every index below is a DFS number or block index derived from the (possibly malformed) CFG;
    // a wild jump target or an inconsistent pred/succ edge can leave a node unreachable (dfsNumber == -1)
    // or a parent unset, so each array access is range-checked rather than trusting the graph shape.
    const auto inRange = [&](int x) { return x >= 0 && x < Nmax; };

    for (int i = N - 1; i >= 1; i--) {
        if ((i & 0xFF) == 0)
            Fission::CheckDecompileDeadline();
        int w = vertex[i];
        if (!inRange(w))
            continue;
        int wIdx = w;

        for (int32_t predId : blocks[wIdx].predecessors) {
            const int v = indexOf(predId);
            if (!inRange(v) || dfsNumber[v] == -1)
                continue; // unreachable / out of range

            int u = eval(dfsNumber[v]);
            if (!inRange(u))
                continue;
            semi[i] = std::min(semi[i], semi[u]);
        }

        if (inRange(semi[i]))
            bucket[semi[i]].push_back(i);
        int p = parent[wIdx];
        if (!inRange(p) || dfsNumber[p] < 0)
            continue; // no valid DFS-tree parent: nothing to link or flush

        const int dp = dfsNumber[p];
        link(dp, i);

        for (int v : bucket[dp]) {
            int u = eval(v);
            if (!inRange(u) || !inRange(v))
                continue;
            if (semi[u] < semi[v])
                idom[v] = u;
            else
                idom[v] = dp;
        }
        bucket[dp].clear();
    }

    idom[0] = -1;

    for (int i = 1; i < N; i++) {
        if (idom[i] != semi[i] && idom[i] >= 0 && idom[i] < N)
            idom[i] = idom[idom[i]];
    }

    return {std::move(vertex), std::move(idom), N};
}

std::vector<int32_t> ImmediateDominators(const AnalyzedFunction &func) {
    const auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return {};
    uint32_t maxId = 0;
    for (const auto &block : blocks)
        maxId = std::max(maxId, block.dwBlockId);
    std::vector<int32_t> result(static_cast<size_t>(maxId) + 1, kUnreachedBlock);
    const auto tree = BuildDominatorTree(func);
    for (int i = 0; i < tree.reached; i++)
        result[blocks[tree.vertex[i]].dwBlockId] = tree.idom[i] == -1 ? -1 : static_cast<int32_t>(blocks[tree.vertex[tree.idom[i]]].dwBlockId);
    return result;
}

DominatorIntervals::DominatorIntervals(const std::vector<int32_t> &idom) : m_idom(idom), m_enter(idom.size(), 0), m_leave(idom.size(), 0) {
    std::vector<std::vector<uint32_t>> children(idom.size());
    std::vector<uint32_t> roots;
    for (size_t id = 0; id < idom.size(); ++id)
        if (idom[id] == -1)
            roots.push_back(static_cast<uint32_t>(id));
        else if (idom[id] >= 0 && static_cast<size_t>(idom[id]) < idom.size())
            children[idom[id]].push_back(static_cast<uint32_t>(id));
    uint32_t clock = 0;
    std::vector<std::pair<uint32_t, size_t>> walk;
    for (const uint32_t root : roots) {
        m_enter[root] = clock++;
        walk.emplace_back(root, 0);
        while (!walk.empty()) {
            auto &[id, next] = walk.back();
            if (next < children[id].size()) {
                const uint32_t child = children[id][next++];
                m_enter[child] = clock++;
                walk.emplace_back(child, 0);
                continue;
            }
            m_leave[id] = clock++;
            walk.pop_back();
        }
    }
}

std::map<int32_t, DominatorInfo> AnalyzeDenominators(const AnalyzedFunction &func) {
    const auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return {};
    const auto [vertex, idom, N] = BuildDominatorTree(func);

    std::map<int32_t, DominatorInfo> info;

    for (int i = 0; i < N; i++) {
        int blockIdx = vertex[i];
        int32_t blockId = blocks[blockIdx].dwBlockId;

        int idomIdx = idom[i];
        if (idomIdx == -1) {
            info[blockId].idom = -1;
        } else {
            int domBlockIdx = vertex[idomIdx];
            info[blockId].idom = blocks[domBlockIdx].dwBlockId;
        }
    }

    for (auto &[blk, di] : info) {
        if (di.idom != -1)
            info[di.idom].children.push_back(blk);
    }

    uint32_t maxId = 0;
    for (const auto &block : blocks)
        maxId = std::max(maxId, block.dwBlockId);
    std::vector<DominatorInfo *> infoOf(static_cast<size_t>(maxId) + 1, nullptr);
    for (auto &[blk, di] : info)
        infoOf[blk] = &di;
    const auto find = [&](int32_t id) { return id >= 0 && static_cast<size_t>(id) < infoOf.size() ? infoOf[id] : nullptr; };

    for (int i = 0; i < N; i++) {
        if ((i & 0xFF) == 0)
            Fission::CheckDecompileDeadline();
        int blkIdx = vertex[i];
        int32_t blkId = blocks[blkIdx].dwBlockId;

        const auto &preds = blocks[blkIdx].predecessors;
        // The entry block also has the implicit function-entry edge.
        if (preds.size() + (i == 0 ? 1 : 0) < 2)
            continue;

        const int32_t stop = infoOf[blkId]->idom;
        for (int32_t pId : preds) {
            if (!find(pId))
                continue;

            // a runner already holding blkId was reached by an earlier predecessor's walk, which went on to the same stop
            for (int32_t runner = pId; runner != -1 && runner != stop;) {
                auto *runnerInfo = find(runner);
                if (!runnerInfo->dominanceFrontier.insert(blkId).second)
                    break;
                runner = runnerInfo->idom;
            }
        }
    }

    return info;
}
