#include "DenominatorAnalysis.hpp"
#include "SafetyGuard.hpp"

std::map<int32_t, DominatorInfo> AnalyzeDenominators(const AnalyzedFunction &func) {
    const auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return {};

    std::unordered_map<int32_t, int> idToIdx;
    for (int i = 0; i < (int)blocks.size(); i++)
        idToIdx[blocks[i].dwBlockId] = i;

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
        enter(idToIdx[entryId], -1);
        while (!stack.empty()) {
            auto &top = stack.back();
            const auto &succs = blocks[top.idx].successors;
            bool descended = false;
            while (top.succIdx < succs.size()) {
                int32_t succ = succs[top.succIdx++];
                auto it = idToIdx.find(succ);
                if (it == idToIdx.end())
                    continue;
                int w = it->second;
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
            auto it = idToIdx.find(predId);
            if (it == idToIdx.end())
                continue;

            int v = it->second;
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

    for (int i = 0; i < N; i++) {
        if ((i & 0xFF) == 0)
            Fission::CheckDecompileDeadline();
        int blkIdx = vertex[i];
        int32_t blkId = blocks[blkIdx].dwBlockId;

        const auto &preds = blocks[blkIdx].predecessors;
        // The entry block also has the implicit function-entry edge.
        if (preds.size() + (i == 0 ? 1 : 0) < 2)
            continue;

        for (int32_t pId : preds) {
            if (!info.contains(pId))
                continue;

            // a runner already holding blkId was reached by an earlier predecessor's walk, which went on to the same stop
            const int32_t stop = info[blkId].idom;
            for (int32_t runner = pId; runner != -1 && runner != stop;) {
                auto &runnerInfo = info[runner];
                if (!runnerInfo.dominanceFrontier.insert(blkId).second)
                    break;
                runner = runnerInfo.idom;
            }
        }
    }

    return info;
}
