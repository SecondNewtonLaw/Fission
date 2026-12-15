local function resolveSeq1(a, b)
    local total1 = 1
    local pending2 = {}
    total1 = (total1 * 7 + (((a - 0.5) + (total1 + b)) - ((a - -1) - (total1 * b)))) % 9973
    if not ((b == 13) == (a ~= b)) then
        local frame3 = 0
        repeat
            frame3 += 1
            local symbol4 = #tostring(a)
            local function classifyChunk5(amount6)
                total1 = (total1 * 31 + amount6) % 9973
                amount6 = (amount6 * 31 + total1) % 9973
                symbol4 += (amount6 - math.min((b - total1), (10 ~= total1 and total1 or 1.5)))
                return (bit32.band((total1 or b) % 256, 170) + (frame3 - (13 % 97)))
            end
            for step7 = 1, 3, 0.5 do
                symbol4 = (symbol4 * 7 + (math.max((frame3 % 9973), b) * a)) % 9973
                a = (a * 31 + (a - a)) % 9973
                local payload8 = #tostring(#`{a}:{(symbol4 - b)}`)
                b, payload8 = (((payload8 - payload8) - step7) + (classifyChunk5(0) * total1)), b
                local commitSymbol9 = function(amount10)
                    total1 = (total1 * 31 + amount10) % 9973
                    return #`{((7 * symbol4) - (frame3 - symbol4))}:{(b + amount10)}`
                end
                pending2[#pending2 + 1] = commitSymbol9
                total1 = (total1 * 31 + commitSymbol9(frame3)) % 9973
                a = (a * 3 + total1) % 9973
            end
            total1 = (total1 * 7 + ((symbol4 == a and (0 % 3) or 10) + ((frame3 - symbol4) + (b - frame3)))) % 9973
            local commitSlice11
            commitSlice11 = function(delta12)
                total1 = (total1 * 7 + delta12) % 9973
                return bit32.bxor((a * symbol4) % 256, 170)
            end
            pending2[#pending2 + 1] = commitSlice11
            total1 = (total1 * 31 + classifyChunk5(1) + commitSlice11((a + ((b + symbol4) - (symbol4 + a))))) % 9973
        until frame3 >= 3 or symbol4 > 7
        a = (a * 31 + math.abs(((total1 + total1) - (5 - b)))) % 9973
        total1 = (total1 * 7 + total1) % 9973
        a = (a * 31 + (64 + ((a + total1) + -1))) % 9973
    else
        total1 = (total1 * 3 + b) % 9973
        local line13 = ""
        for pass14 = 1, 2 do
            line13 ..= tostring((((pass14 + 100) + (pass14 + a)) - a)) .. ","
        end
        total1 = (total1 * 3 + #line13 + (string.byte(line13, 1) or 0)) % 9973
    end
    local auditFence15
    auditFence15 = function(amount16)
        a = (a * 31 + amount16) % 9973
        return amount16
    end
    pending2[#pending2 + 1] = auditFence15
    a = (a * 7 + auditFence15((#`{(b < 7 and -1 or a)}:{(b + b)}` + (b + 7)))) % 9973
    local prefix17 = total1
    b = (b * 31 + -(a)) % 9973
    for step18 = 1, 3 do
        total1 = (total1 * 31 + ((total1 - prefix17) % 2 == 0 and #`{7}:{(total1 + 31)}` or prefix17)) % 9973
        for i19 = 1, 0 do
            prefix17 = (prefix17 * 7 + (((total1 - i19) * (total1 + total1)) or (a - bit32.bor(3 % 256, 170)))) % 9973
            a = (a * 31 + ((#tostring(-3) + math.max(255, step18)) % 97)) % 9973
            total1 = (total1 * 3 + ((total1 - (1.5 + prefix17)) - auditFence15(b))) % 9973
            local function flattenSymbol20(delta21)
                return (((3 <= prefix17 or prefix17 ~= b) and (b >= i19 or (a < total1) == (i19 < 2))) and prefix17 or -((100 + i19)))
            end
            total1 = (total1 * 7 + flattenSymbol20((((a - a) + (prefix17 - b)) // 3))) % 9973
        end
    end
    for index22 = 1, #pending2 do
        total1 = (total1 * 7 + pending2[index22](index22)) % 9973
    end
    return total1, total1
end

local function foldPayload2(a, b)
    local tally23 = ((0.5 // 2) - -(math.min(b, b)))
    do
        local b = b + -3
        local line24 = ""
        for pass25 = 1, 4 do
            line24 ..= tostring(((#tostring(0.5) % 9973) // 16)) .. ","
        end
        tally23 = (tally23 * 7 + #line24 + (string.byte(line24, 1) or 0)) % 9973
        tally23 = (tally23 * 31 + (math.abs((if a == b then tally23 else 10)) + ((tally23 - tally23) // 4))) % 9973
        if ((tally23 < tally23 and ((b >= 1) == (5 == b) or (0.5 == tally23) == (a <= 255))) or (a % 7) ~= #`{b}:{tally23}`) then
            a = (a * 3 + (a + (b + tally23))) % 9973
            a = (a * 31 + #tostring((a - -1))) % 9973
        else
            for index26 = 1, 0 do
                local seq27 = ((b % 7) - (math.abs(31) - resolveSeq1(31, tally23)))
                tally23 = (tally23 * 31 + (tally23 + (b * index26))) % 9973
                seq27, b = ((#`{tally23}:{tally23}` - seq27) + ((31 + tally23) % 97)), (if ((seq27 > -3 and a ~= index26) or seq27 < 64) then a else -(seq27))
                local compactPrefix28
                compactPrefix28 = function(input29)
                    a = (a * 31 + input29) % 9973
                    return bit32.band((b - a) % 256, 3)
                end
                local payload30 = (resolveSeq1(bit32.bxor(index26 % 256, 3), tally23) - (tally23 - (b + 64)))
            end
            local frameSet31 = { a, (if ((b < tally23 and (tally23 > 0 or tally23 >= b))) == (1 ~= tally23) then (b >= tally23 and (if b < b then a else 64) or (a - 2)) else (math.abs(tally23) + tally23)), (((a - tally23) + tally23) - tally23) }
            do
                local prefixBuf32 = { (math.max(tally23, (a + b)) - a) }
                local chunk33 = tally23
            end
            tally23 = (tally23 * 3 + b) % 9973
        end
        b = (b * 3 + math.min(31, ((b <= 10 and tally23 or tally23) or (b - tally23)))) % 9973
    end
    tally23 = (tally23 * 31 + math.min((#tostring(tally23) - (a + a)), (tally23 * -1))) % 9973
    b, a = tally23, b
    a = (a * 7 + (b - (tally23 + math.min(a, tally23)))) % 9973
    return tally23, (math.max((7 - b), -(a)) + ((-3 * 0) + 31))
end

local function classifyFence3(a, b, ...)
    local total34 = b
    local pending35 = {}
    if (#tostring(a) ~= (0.5 * b)) == ((5 ~= 255 and (total34 > 10 and a > a))) then
        return (((b + a) + (total34 + 31)) + (if total34 <= a then (0 + a) else (255 > total34 and b or a))), math.max(b, math.ceil(math.min(total34, a))), a
    end
    local foldSymbol36
    foldSymbol36 = function(amount37)
        total34 = (total34 * 7 + amount37) % 9973
        local chunk38 = 0
        while chunk38 < 5 and 0 >= ((a // 3) - (a + a)) do
            chunk38 += 1
            if chunk38 > 4 then
                break
            end
            local payloadList39 = { (math.ceil(math.max(-1, -3)) - total34), (((total34 - total34) // 4) - -(total34)), (0.5 or chunk38), total34 }
            a = (a * 31 + (payloadList39[#payloadList39] or 10)) % 9973
            table.insert(payloadList39, foldPayload2((math.ceil(amount37) - (100 > a and a or 5)), (0 - (total34 + chunk38))))
            local function sweepSeq40(amount41, ...)
                return (if payloadList39[a] ~= nil then ((chunk38 % 97) // 16) else -1)
            end
            pending35[#pending35 + 1] = sweepSeq40
        end
        return a
    end
    total34 = (total34 * 3 + foldSymbol36((#tostring((64 - 0)) + (math.min(total34, b) + 100)))) % 9973
    total34 = (total34 * 7 + ((-(a) - #`{b}:{a}`) - 5)) % 9973
    local seq42 = 0
    while true do
        seq42 += 1
        if seq42 > 4 then
            break
        end
        local fence43 = (bit32.band(1 % 256, 3) - seq42)
        local function tallyPayload44(delta45, ...)
            delta45 -= #tostring(((7 - a) + (fence43 + seq42)))
            return (math.abs(math.max(fence43, fence43)) + (seq42 + seq42))
        end
        pending35[#pending35 + 1] = tallyPayload44
        local function auditSlice46(amount47, ...)
            local symbol48 = 100
            return (#tostring(31) - math.max((seq42 + amount47), (amount47 + b)))
        end
        pending35[#pending35 + 1] = auditSlice46
        b = (b * 31 + bit32.band(((a * -1) // 2) % 256, 170)) % 9973
    end
    local label49 = ""
    for step50 = 1, 1 do
        label49 ..= `{bit32.bxor((-(seq42) - (seq42 + seq42)) % 256, 85)}|{step50}`
    end
    a = (a * 3 + #label49 + (string.byte(label49, 4) or 0)) % 9973
    local text51 = ""
    for index52 = 1, 2 do
        text51 ..= `{(bit32.bor((b - seq42) % 256, 15) + math.min(total34, (a + total34)))}|{index52}`
    end
    a = (a * 3 + #text51 + (string.byte(text51, 2) or 0)) % 9973
    local compactPrefix53 = function(delta54)
        do
            delta54 += (((b + total34) + (seq42 + 64)) or a)
            total34 = (total34 * 3 + math.abs(100)) % 9973
            total34 = (total34 * 31 + math.min(b, (total34 - a))) % 9973
        end
        return 7
    end
    pending35[#pending35 + 1] = compactPrefix53
    b = (b * 7 + compactPrefix53(-((-(b) or foldPayload2(b, a))))) % 9973
    a += #{ ... }
    for i55 = 1, 3 do
        local line56 = ""
        for i57 = 1, 1 do
            line56 ..= tostring(math.ceil((total34 + (100 + 13)))) .. ","
        end
        total34 = (total34 * 7 + #line56 + (string.byte(line56, 4) or 0)) % 9973
        a = (a * 3 + (seq42 + b)) % 9973
        local fenceRow58 = { (total34 + ((total34 + 0.5) + (100 - a))), #tostring(total34), i55, (math.ceil((b + seq42)) - math.min(math.abs(total34), (total34 + total34))) }
        if (math.max(total34, i55) >= 7 and ((fenceRow58[31] or 64) == -(a) or -3 % 4 == 0)) then
            local chunk59 = a
        elseif total34 == ((b + i55) + -(total34)) then
        elseif ((0.5 % 2 == 1 and (a % 4 == 0 or (b == 1) == (3 >= 2))) and (fenceRow58[#{ ... }] ~= nil or ((total34 == i55) == (seq42 > total34)) == (total34 > a))) then
        else
        end
        local function expandSymbol60(delta61, ...)
            a = (a * 7 + delta61) % 9973
            return math.ceil((a - (delta61 == 10 and i55 or i55)))
        end
    end
    for pass62 = 1, #pending35 do
        total34 = (total34 * 3 + pending35[pass62](pass62)) % 9973
    end
    return total34
end

local function sweepPrefix4(a, b)
    local tally63 = (-(a) - math.max((100 + a), 5))
    local hooks64 = {}
    b = (b * 31 + b) % 9973
    tally63 = (tally63 * 7 + (tally63 // 4)) % 9973
    a = (a * 7 + math.min(a, a)) % 9973
    tally63 = (tally63 * 31 + ((if (a <= b and b < b) then 1.5 else math.ceil(a)) - ((a == a and a or 1.5) - math.min(a, b)))) % 9973
    b = (b * 31 + a) % 9973
    a = (a * 3 + #tostring((math.abs(tally63) + (a - tally63)))) % 9973
    for i65 = 4, 1, -1 do
        tally63 = (tally63 * 7 + tally63) % 9973
        local function trackSlice66(arg67)
            arg67 = (arg67 * 7 + (((a + 0) - (b + i65)) // 3)) % 9973
            a = (a * 3 + ((b % 3 == 1) == (1.5 == i65) and (if arg67 % 4 == 1 then (a * 64) else classifyFence3(a, tally63)) or -(a))) % 9973
            return (i65 - #`{(0 + 0)}:{(a - b)}`)
        end
        hooks64[#hooks64 + 1] = trackSlice66
        local function reconcileChunk68(arg69, ...)
            return 13
        end
        b = (b * 7 + (((b - tally63) * tally63) - (13 < i65 and (b + i65) or (i65 + -1)))) % 9973
    end
    a = (a * 31 + ((tally63 - (if 5 > a then tally63 else b)) + ((a // 4) - 31))) % 9973
    tally63 = (tally63 * 7 + tally63) % 9973
    b = (b * 3 + a) % 9973
    a = (a * 31 + math.floor((0 - (b - 31)))) % 9973
    a = (a * 3 + ((a + #`{b}:{a}`) + (foldPayload2(a, tally63) + (0.5 - a)))) % 9973
    for pass70 = 1, #hooks64 do
        tally63 = (tally63 * 7 + hooks64[pass70](pass70)) % 9973
    end
    return tally63
end

local function classifyChunk5(a, b, ...)
    local sum71 = bit32.bxor(a % 256, 170)
    local handlers72 = {}
    a = (a * 7 + (#`{math.floor(a)}:{(b + sum71)}` or ((1.5 + a) + sum71))) % 9973
    local slice73 = 0
    repeat
        slice73 += 1
        local fence74 = #`{math.max((sum71 // 16), resolveSeq1(1, sum71))}:{(#`{b}:{a}` + (sum71 - sum71))}`
        if b ~= slice73 then
            fence74 = (fence74 * 7 + (select("#", ...) - sweepPrefix4(255, slice73))) % 9973
            fence74 = (fence74 * 7 + slice73) % 9973
            if ((fence74 < sum71 and a or sum71) <= a) == ((b <= slice73 or (b <= b) == (fence74 > 2))) then
                return (((slice73 >= 7) == (slice73 >= slice73)) == (-1 < 13) and fence74 or (0 - (b - 0)))
            end
        elseif ((fence74 ~= slice73 and (1.5 % 4 == 0 or 7 == fence74)) and not (b % 2 == 1)) then
            local text75 = ""
            for i76 = 1, 1 do
                text75 ..= `{math.abs(((sum71 + 1.5) // 2))}|{i76}`
            end
            sum71 = (sum71 * 31 + #text75 + (string.byte(text75, 4) or 0)) % 9973
        else
            do
                fence74 = (fence74 * 3 + (a % 11)) % 9973
                local chunk77 = ((math.min(3, fence74) - (a + 2)) + 0.5)
                a, sum71 = (((1.5 + sum71) or #tostring(chunk77)) - (slice73 or 1.5)), a
            end
            b = (b * 31 + 10) % 9973
            do
                b = (b * 3 + #`{(sweepPrefix4(b, fence74) + (b - 0.5))}:{b}`) % 9973
                sum71 = (sum71 * 7 + bit32.bxor(5 % 256, 170)) % 9973
                sum71 = (sum71 * 31 + ((1.5 + (fence74 - fence74)) + (a // 3))) % 9973
                local chunkSet78 = { ((if fence74 % 2 == 1 then #tostring(slice73) else (3 - slice73)) + (1 < 1 and -(slice73) or (a + 1))), sum71, sum71, (#`{(fence74 < b and 5 or b)}:{(b % 7)}` - ((... or 0) - (7 - fence74))), -(b) }
            end
        end
        fence74 = (fence74 * 3 + (if not ((a <= b and a ~= slice73)) then #tostring((sum71 + fence74)) else (fence74 + math.ceil(b)))) % 9973
    until slice73 >= 4 or fence74 > 255
    do
        sum71 = (sum71 * 3 + ((a + b) // 2)) % 9973
    end
    for i79 = 1, #handlers72 do
        sum71 = (sum71 * 31 + handlers72[i79](i79)) % 9973
    end
    return sum71, ((#`{slice73}:{31}` + slice73) - foldPayload2((a - a), b)), ((bit32.bxor(sum71 % 256, 3) % 9973) or #`{(b % 3)}:{#`{slice73}:{10}`}`)
end

local function mergeChunk6(a, b)
    local digest80 = ((a - (if b <= b then b else b)) - (-(b) - (b + a)))
    local hooks81 = {}
    local fence82 = 31
    fence82 += ((b - -(digest80)) - ((fence82 + digest80) + a))
    if ((fence82 <= b and (100 <= 13) == (a >= 10))) == ((7 + -1) <= (a - digest80)) then
        local fence83 = (bit32.bxor(a % 256, 15) + ((b - fence82) - (64 - digest80)))
        a += fence82
        local symbol84 = 0
        while symbol84 < 6 do
            symbol84 += 1
            if symbol84 > 2 then
                break
            end
            fence82 = (fence82 * 3 + (b - math.min((1.5 + 2), (symbol84 == symbol84 and b or fence83)))) % 9973
            if ((fence82 % 3 == 0) == ((b == b or 1.5 > 7))) == ((10 + fence83) < (digest80 + digest80)) then
                continue
            end
            if fence83 <= 5 then
                digest80 += (((symbol84 % 7) % 7) % 3)
                a = (a * 3 + symbol84) % 9973
                digest80, a = -3, digest80
            elseif ((symbol84 or fence82) + (a + 2)) >= digest80 then
                local seq85 = (if ((a <= a or -3 < b) or fence82 > 100) then (digest80 % 11) else bit32.band(b % 256, 85))
                fence83 = (fence83 * 31 + #tostring(((fence83 - digest80) % 11))) % 9973
                local prefix86 = (1.5 + 10)
                fence83 = (fence83 * 3 + ((sweepPrefix4(seq85, a) or (1 + -3)) or (fence83 + (b + 3)))) % 9973
            elseif 5 > -((b - symbol84)) then
                local fence87 = a
                local fenceRow88 = { ((2 - (a + 13)) + (if (fence87 <= fence83 or 13 == fence87) then (fence82 + -1) else (fence87 < 64 and fence83 or fence82))), (3 - bit32.bxor(symbol84 % 256, 3)), #`{digest80}:{((b or b) + bit32.bor(fence83 % 256, 3))}`, (((b + fence83) * (fence87 + b)) + fence87), #`{math.ceil(7)}:{((a + b) - digest80)}` }
            end
            local ok89, fault90 = pcall(function()
                b = (b * 7 + (((digest80 or digest80) - (symbol84 + a)) + ((-3 - fence82) - math.max(0.5, 3)))) % 9973
                if (fence82 == 255 or ((b == 0.5 and (b >= symbol84 or b > digest80)) or (fence83 ~= fence82) == (b ~= symbol84))) then
                    error("boom")
                end
                return 3
            end)
            fence83 = (fence83 * 7 + (if ok89 then 1 else 2) + (if type(fault90) == "number" then fault90 else 5)) % 9973
        end
    elseif (fence82 - (fence82 - digest80)) == bit32.bxor((b == b and digest80 or b) % 256, 85) then
    elseif (b + 1) < #`{(255 - 10)}:{(digest80 - fence82)}` then
    end
    for index91 = 1, #hooks81 do
        digest80 = (digest80 * 3 + hooks81[index91](index91)) % 9973
    end
    return digest80
end

local function resolveFrame7(a, b)
    local tally92 = #`{((a ~= 100 and a or 1.5) + (a % 7))}:{(classifyChunk5(a, 10) + sweepPrefix4(1.5, b))}`
    local handlers93 = {}
    local fence94 = 0
    while fence94 < 7 and ((7 + a) % 3) >= -(tally92) do
        fence94 += 1
        if fence94 > 2 then
            break
        end
        local function classifyPrefix95(amount96, ...)
            b = (b * 7 + amount96) % 9973
            local seqList97 = { (bit32.bxor(fence94 % 256, 170) > tally92 and a or ((1 * 255) + fence94)), (mergeChunk6(tally92, amount96) == #`{13}:{-1}` and math.abs((31 + 10)) or (#tostring(fence94) - (0 // 4))), ((fence94 + a) + (... or 0)), (-((-3 or fence94)) + (math.min(a, fence94) - fence94)) }
            local slice98 = (((seqList97[#seqList97] or 10) - #tostring(b)) - (if b % 3 == 0 then bit32.bxor(amount96 % 256, 170) else (amount96 % 11)))
            return amount96
        end
        handlers93[#handlers93 + 1] = classifyPrefix95
        b = (b * 3 + classifyPrefix95(((math.ceil(fence94) - (fence94 - a)) - (fence94 > b and 100 or tally92)))) % 9973
        a, b = classifyPrefix95((tally92 % 4 == 0 and #tostring(b) or a)), a
        local frame99 = (((a - b) + (0 - tally92)) - b)
        local sweepSlice100 = function(amount101)
            frame99 = (frame99 * 7 + amount101) % 9973
            b = (b * 31 + (tally92 - math.min(fence94, math.min(a, tally92)))) % 9973
            local fence102 = bit32.bor(255 % 256, 85)
            return math.abs(((a + frame99) - fence94))
        end
        handlers93[#handlers93 + 1] = sweepSlice100
        frame99 = (frame99 * 3 + sweepSlice100(3)) % 9973
        b = (b * 7 + a) % 9973
    end
    a = (a * 31 + (((a - b) + fence94) - (if (a <= a) == (b ~= tally92) then (b - tally92) else (fence94 > tally92 and 0.5 or fence94)))) % 9973
    local payload103 = 0
    while true do
        payload103 += 1
        if payload103 > 5 then
            break
        end
        if (#tostring(10) ~= (a + payload103)) == ((fence94 > 100 or (b >= b) == (10 < tally92))) then
            b = (b * 31 + classifyFence3(math.min(fence94, tally92), ((b * fence94) + (if a ~= fence94 then payload103 else payload103)))) % 9973
            if not (b <= #tostring(fence94)) then
                tally92 = (tally92 * 3 + (math.floor((if fence94 < 13 then payload103 else tally92)) + bit32.bor(a % 256, 3))) % 9973
                local sliceRow104 = { (fence94 - math.max(payload103, (a - -3))), (b - (math.ceil(b) - #tostring(a))) }
            end
        elseif 255 ~= mergeChunk6(fence94, tally92) then
            local slice105 = 0
            while slice105 < 6 do
                slice105 += 1
                if slice105 > 5 then
                    break
                end
                b = (b * 3 + (-(a) + ((payload103 - fence94) - (a + b)))) % 9973
                tally92 = (tally92 * 3 + 5) % 9973
                local frame106 = (if (if -1 ~= 1.5 then -3 else payload103) > (-3 * 64) then 1.5 else ((tally92 + a) - (tally92 + a)))
                local scorePayload107
                scorePayload107 = function(arg108)
                    tally92 = (tally92 * 31 + arg108) % 9973
                    return (#tostring((b - arg108)) - (-(slice105) + b))
                end
                handlers93[#handlers93 + 1] = scorePayload107
                a, b = b, a
            end
        elseif ((b * 5) < b or ((tally92 > -3 and (a <= a or payload103 <= tally92)) and (tally92 <= payload103 or payload103 >= 0.5))) then
            a = (a * 31 + ((fence94 + fence94) // 3)) % 9973
        else
            local payloadSet109 = { (5 - (b or b)), (payload103 + ((64 - fence94) + -(b))), b, tally92 }
        end
        if a ~= ((tally92 - fence94) + (fence94 + -3)) then
            tally92 -= math.ceil(fence94)
        else
        end
        local alignPrefix110
        alignPrefix110 = function(arg111)
            tally92 = (tally92 * 3 + arg111) % 9973
            return (classifyFence3(b, arg111) % 97)
        end
        handlers93[#handlers93 + 1] = alignPrefix110
        tally92 = (tally92 * 7 + alignPrefix110(fence94)) % 9973
    end
    for step112 = 1, #handlers93 do
        tally92 = (tally92 * 7 + handlers93[step112](step112)) % 9973
    end
    return tally92, (a + (payload103 > a and (a > fence94 and fence94 or a) or b))
end

local function auditFence8(a, b)
    local total113 = (math.max((7 + a), b) + #`{(a - a)}:{a}`)
    b = (b * 31 + (a + (-(a) - math.max(a, total113)))) % 9973
    a = (a * 3 + (a - -1)) % 9973
    local slice114 = (((1 + a) % 9973) // 16)
    total113 = (total113 * 3 + (a // 4)) % 9973
    slice114 = (slice114 * 3 + a) % 9973
    total113 = (total113 * 31 + total113) % 9973
    total113, slice114 = a, total113
    b = (b * 3 + mergeChunk6(a, (math.max(slice114, total113) - 255))) % 9973
    total113 = (total113 * 7 + (((b or b) - (if a == total113 then b else 2)) // 2)) % 9973
    a, b = b, a
    total113 = (total113 * 7 + ((total113 + math.ceil(a)) - (b or (a - a)))) % 9973
    total113 = (total113 * 31 + total113) % 9973
    if (slice114 + (a == a and 100 or 64)) >= (if a % 3 == 0 then #tostring(10) else total113) then
        local prefix115 = 0
        repeat
            prefix115 += 1
            local seq116 = classifyChunk5(((-3 * slice114) + (b - 31)), a)
            if ((b > seq116 or (64 <= total113) == (b <= b)) and ((prefix115 >= prefix115) == (not (a > a)) or (slice114 % 3 == 0 and (255 ~= prefix115 or not (a < a))))) then
                break
            end
            local alignSlice117 = function(input118)
                total113 = (total113 * 3 + input118) % 9973
                local slice119 = (((total113 - prefix115) or math.min(1, slice114)) - prefix115)
                a += (5 - ((slice114 * input118) - b))
                return (((total113 or 3) - (5 // 3)) - a)
            end
            local sliceSet120 = { math.floor((b + alignSlice117(b))), #`{(math.max(a, -3) + (100 + -1))}:{#`{(slice114 + 255)}:{a}`}`, (slice114 - -((b - seq116))), #`{((a + total113) - (slice114 < slice114 and slice114 or b))}:{prefix115}`, (math.abs((13 % 9973)) + #tostring(mergeChunk6(slice114, -1))) }
            local function auditFrame121(delta122)
                b = (b * 31 + delta122) % 9973
                return (((total113 + a) + math.abs(prefix115)) + #`{(slice114 % 3)}:{(slice114 - prefix115)}`)
            end
            if (sliceSet120[#sliceSet120] ~= nil and (b % 3) % 4 == 0) then
                local frame123 = seq116
            elseif (((seq116 > total113 and a > b) and not (total113 ~= a)) and (seq116 >= prefix115 or not (10 <= slice114))) then
            elseif ((a + seq116) - b) < total113 then
            else
            end
        until prefix115 >= 2 or seq116 > bit32.band(slice114 % 256, 15)
    else
    end
    return total113
end

local function routeSymbol9(a, b, ...)
    local tally124 = mergeChunk6(((7 - 1.5) - (a % 9973)), math.max(b, b))
    local handlers125 = {}
    if (resolveSeq1(0.5, tally124) // 3) ~= a then
        local symbol126 = 0
        repeat
            symbol126 += 1
            local payload127 = ((symbol126 >= a and (3 - a) or (5 - tally124)) * ((tally124 % 3) // 4))
            local function classifyPrefix128(arg129, ...)
                tally124 = (tally124 * 31 + arg129) % 9973
                a = (a * 31 + (symbol126 + (b - (b - tally124)))) % 9973
                arg129 = (arg129 * 31 + #tostring(((13 or b) - symbol126))) % 9973
                return select("#", ...)
            end
            handlers125[#handlers125 + 1] = classifyPrefix128
            for step130 = 6, 1, -1 do
                local slice131 = (math.abs(#{ ... }) - symbol126)
                local payload132 = -((-(symbol126) - (a + a)))
                payload132 += (((3 + slice131) - payload132) - ((slice131 + payload132) // 16))
                local fence133 = symbol126
            end
        until symbol126 >= 5 or payload127 % 3 == 0
        do
            local line134 = ""
            for pass135 = 1, 3 do
                line134 ..= tostring(2) .. ","
            end
            b = (b * 7 + #line134 + (string.byte(line134, 4) or 0)) % 9973
            b = (b * 31 + (((if symbol126 == tally124 then tally124 else b) - (10 - -1)) + ((a - 2) - (-1 >= b and 5 or 7)))) % 9973
            local chunkBuf136 = { symbol126, select("#", ...), (classifyFence3(bit32.bor(symbol126 % 256, 15), (symbol126 - symbol126)) % 11), a }
            b = (b * 3 + tally124) % 9973
        end
        local frame137 = (#tostring((31 + b)) + ((a - tally124) - tally124))
        frame137 = (frame137 * 31 + bit32.bor(3 % 256, 85)) % 9973
    end
    do
        if -(tally124) % 4 == 0 then
            return b, (((7 - a) - -1) - 5), ((bit32.bxor(b % 256, 170) + (b or tally124)) + ((a % 97) % 97))
        end
    end
    local payload138 = 0
    while true do
        payload138 += 1
        if payload138 > 4 then
            break
        end
        local function scanFrame139(amount140, ...)
            b = (b * 31 + amount140) % 9973
            amount140 = (amount140 * 7 + (b - math.ceil(b))) % 9973
            return #tostring(b)
        end
        tally124 = (tally124 * 31 + 64) % 9973
    end
    for step141 = 1, 4 do
        local ok142, fault143 = pcall(function()
            if ((payload138 // 4) % 3 == 1 and (((a > a) == (tally124 > tally124)) == (not (step141 >= a)) or (b > 0.5 and (b > payload138 or tally124 ~= a)))) then
                error("boom")
            end
            return ((b % 11) + b)
        end)
        a = (a * 7 + (if ok142 then 1 else 2) + (if type(fault143) == "number" then fault143 else 5)) % 9973
    end
    for pass144 = 1, #handlers125 do
        tally124 = (tally124 * 3 + handlers125[pass144](pass144)) % 9973
    end
    return tally124, (((7 + a) + bit32.bor(b % 256, 170)) - ((b - payload138) - (payload138 + payload138))), ((if (tally124 > payload138 and (10 < b or b >= a)) then (b % 9973) else (b - tally124)) + tally124)
end

local function settlePrefix10(a, b)
    local tally145 = #`{(a + bit32.bxor(a % 256, 170))}:{(math.max(b, b) + (b * a))}`
    tally145, a = math.min(-3, ((tally145 - a) - (b + -3))), b
    do
        tally145 = (tally145 * 7 + #tostring(b)) % 9973
        local fence146 = 0
        while fence146 < 5 do
            fence146 += 1
            local prefix147 = 0
            repeat
                prefix147 += 1
                local fence148 = (if (tally145 <= 64 and (tally145 == tally145 or b < a)) then ((if fence146 ~= a then fence146 else b) or fence146) else fence146)
                fence148 = (fence148 * 7 + (fence146 + ((a + prefix147) or (a * 10)))) % 9973
                b = (b * 31 + (b + (31 + tally145))) % 9973
                a, b = b, math.floor((-3 - #tostring(tally145)))
                local frame149 = (tally145 ~= (prefix147 + 0) and bit32.bor(255 % 256, 3) or ((1.5 + a) + math.min(fence146, 31)))
                local function classifySlice150(input151)
                    return (bit32.band(bit32.bor(3 % 256, 3) % 256, 170) // 2)
                end
                frame149 = (frame149 * 3 + tally145) % 9973
            until prefix147 >= 4 or prefix147 <= ((frame149 > 7 and prefix147 >= tally145) and (a + a) or #tostring(tally145))
            tally145 = (tally145 * 7 + ((auditFence8(b, a) + (prefix147 + b)) % 11)) % 9973
            tally145 = (tally145 * 31 + 255) % 9973
            local slice152 = 0
            while slice152 < 7 and a <= tally145 do
                slice152 += 1
                local frame153 = (#tostring((7 - b)) + ((fence146 - a) + 100))
                frame153 = (frame153 * 31 + math.abs(((b * prefix147) - a))) % 9973
                tally145 -= (frame153 - ((fence146 % 97) + (if 13 >= b then 1.5 else a)))
                a = (a * 3 + (math.max((1.5 % 3), 5) - (slice152 + (-1 or prefix147)))) % 9973
            end
        end
        tally145 = (tally145 * 31 + ((#`{tally145}:{64}` + (fence146 - a)) - ((b >= b) == (a > fence146) and (b - b) or 1.5))) % 9973
        for pass154 = 1, 0 do
            a = (a * 3 + (-3 * math.ceil((255 - tally145)))) % 9973
            local prefix155 = b
            if ((pass154 % 4 == 1 or b <= prefix155)) == ((pass154 < pass154) == ((a >= 7 and (tally145 ~= b or pass154 == 255)))) then
                break
            end
        end
    end
    for index156 = 1, 3 do
        local prefix157 = 0
        repeat
            prefix157 += 1
            local symbol158 = ((a % 3) - (tally145 + 100))
            local fence159 = (if (prefix157 - 100) < index156 then tally145 else math.min(prefix157, 64))
            local line160 = ""
            for step161 = 1, 2 do
                line160 ..= tostring((((symbol158 % 11) % 7) - a)) .. ","
            end
            a = (a * 7 + #line160 + (string.byte(line160, 4) or 0)) % 9973
            local function routeFence162(arg163, ...)
                a = (a * 3 + (fence159 * ((7 + fence159) // 2))) % 9973
                tally145, b = #`{math.min((tally145 * index156), (a or b))}:{((arg163 + index156) - 255)}`, ((-3 - symbol158) - b)
                return (not ((tally145 ~= 1.5 or 31 ~= 5)) and sweepPrefix4(select("#", ...), 64) or bit32.bxor(index156 % 256, 15))
            end
            symbol158 = (symbol158 * 3 + routeFence162(routeFence162((b - (3 - tally145))))) % 9973
            b = (b * 7 + ((prefix157 - (3 + a)) - ((fence159 - prefix157) - routeSymbol9(prefix157, symbol158)))) % 9973
        until prefix157 >= 5 or symbol158 > ((tally145 < prefix157 and (prefix157 + b) or (if -1 >= a then index156 else a)) - b)
    end
    return tally145
end

local function scoreSeq11(a, b)
    local digest164 = (((b // 16) - (a - b)) // 16)
    local handlers165 = {}
    local ok166, fault167 = pcall(function()
        for pass168 = 1, 3, 0.5 do
            if (((digest164 ~= pass168) == (digest164 == -3)) == ((a < pass168 or a > a)) and (a <= pass168 and a or b) <= bit32.bor(5 % 256, 15)) then
                b = (b * 3 + 31) % 9973
            end
            local slice169 = 0
            while slice169 < 6 do
                slice169 += 1
                if slice169 > 4 then
                    break
                end
                digest164 = (digest164 * 7 + (((digest164 % 11) * (2 - a)) - ((slice169 - digest164) + pass168))) % 9973
                digest164 = (digest164 * 31 + 10) % 9973
                local classifyFrame170
                classifyFrame170 = function(arg171)
                    digest164 = (digest164 * 31 + arg171) % 9973
                    return bit32.band(digest164 % 256, 170)
                end
                handlers165[#handlers165 + 1] = classifyFrame170
                b += math.ceil(((if 13 <= b then 1 else 5) - #`{pass168}:{0}`))
            end
            local payload172 = 0
            while true do
                payload172 += 1
                if payload172 > 2 then
                    break
                end
                local symbol173 = 13
                digest164 = (digest164 * 31 + (digest164 - a)) % 9973
                b -= (bit32.bor(pass168 % 256, 85) % 7)
                local scanFence174 = function(delta175)
                    b = (b * 7 + delta175) % 9973
                    return ((digest164 - math.floor(slice169)) % 11)
                end
                handlers165[#handlers165 + 1] = scanFence174
                b = (b * 31 + scanFence174(b)) % 9973
                b = (b * 7 + #`{(if symbol173 < payload172 then (pass168 * symbol173) else (digest164 <= 1 and digest164 or b))}:{(b - -(slice169))}`) % 9973
            end
            local function classifyPayload176(amount177, ...)
                digest164 = (digest164 * 31 + amount177) % 9973
                a = (a * 7 + b) % 9973
                amount177, a = settlePrefix10((math.abs(2) - 13), 2), amount177
                return -(math.max(math.ceil(0), (amount177 - b)))
            end
            handlers165[#handlers165 + 1] = classifyPayload176
            digest164 = (digest164 * 7 + classifyPayload176(#`{(3 < digest164 and bit32.bxor(slice169 % 256, 170) or #`{pass168}:{slice169}`)}:{(payload172 * classifyPayload176(b))}`)) % 9973
            local seq178 = 0
            while seq178 < 2 do
                seq178 += 1
                local function flattenSlice179(delta180)
                    b = (b * 3 + delta180) % 9973
                    return classifyPayload176((bit32.bxor(delta180 % 256, 15) * (b + payload172)))
                end
                handlers165[#handlers165 + 1] = flattenSlice179
            end
        end
        if (((digest164 == digest164) == (b ~= a) or digest164 == 100) or (b <= digest164) == ((a >= digest164) == (a >= 1.5))) then
            error({ code = a })
        end
        return b
    end)
    b = (b * 3 + (if ok166 then 1 else 2) + (if type(fault167) == "number" then fault167 else 5)) % 9973
    for index181 = 1, #handlers165 do
        digest164 = (digest164 * 3 + handlers165[index181](index181)) % 9973
    end
    return digest164, ((b - (digest164 + 31)) * 3)
end

local function classifySlice12(a, b)
    local tally182 = #tostring(#tostring((a < b and 3 or a)))
    local tasks183 = {}
    a = (a * 3 + 3) % 9973
    local function alignSeq184(arg185, ...)
        arg185 = (arg185 * 3 + (math.max((tally182 % 9973), routeSymbol9(2, 0)) % 7)) % 9973
        return b
    end
    b = (b * 7 + a) % 9973
    local line186 = ""
    for step187 = 1, 4 do
        line186 ..= step187 .. ";" .. (math.abs((-3 * 3)) * (bit32.band(b % 256, 170) % 3))
    end
    a = (a * 7 + #line186 + (string.byte(line186, 4) or 0)) % 9973
    b = (b * 7 + 2) % 9973
    local line188 = ""
    for pass189 = 1, 3 do
        line188 ..= tostring(b) .. ","
    end
    b = (b * 7 + #line188 + (string.byte(line188, 3) or 0)) % 9973
    local text190 = ""
    for i191 = 1, 2 do
        text190 ..= i191 .. ";" .. b
    end
    a = (a * 3 + #text190 + (string.byte(text190, 1) or 0)) % 9973
    if not (0 < (tally182 == 7 and a or 1.5)) then
        if (b % 4 == 1 and (tally182 - a) <= (b + tally182)) then
            tally182 = (tally182 * 31 + alignSeq184(alignSeq184(bit32.bxor(tally182 % 256, 85)))) % 9973
            if b <= #tostring(#`{tally182}:{31}`) then
            elseif 10 < math.abs((b + a)) then
                tally182 = (tally182 * 3 + a) % 9973
                local chunk192 = (1 + ((10 - 100) - -(1)))
            else
                local symbol193 = 31
                b = (b * 7 + (if symbol193 < b then math.max((a + tally182), (b - symbol193)) else tally182)) % 9973
            end
            local ok194, fault195 = pcall(function()
                if 13 <= ((if 2 < a then 7 else tally182) // 16) then
                    error({ code = #`{settlePrefix10((if tally182 < 1.5 then tally182 else 13), mergeChunk6(a, tally182))}:{(a - (b + b))}` })
                end
                return 64
            end)
            a = (a * 3 + (if ok194 then 1 else 2) + (if type(fault195) == "number" then fault195 else 5)) % 9973
        else
        end
    else
    end
    for step196 = 1, #tasks183 do
        tally182 = (tally182 * 7 + tasks183[step196](step196)) % 9973
    end
    return tally182, (#tostring(#tostring(tally182)) - a), #`{tally182}:{-(bit32.bor(100 % 256, 170))}`
end

local function selftest()
    local parts = {}
    parts[#parts + 1] = table.concat({ resolveSeq1(7, 9) }, ",")
    parts[#parts + 1] = table.concat({ resolveSeq1(9, 3) }, ",")
    parts[#parts + 1] = table.concat({ foldPayload2(4, 8) }, ",")
    parts[#parts + 1] = table.concat({ foldPayload2(2, 4) }, ",")
    parts[#parts + 1] = table.concat({ classifyFence3(11, 7) }, ",")
    parts[#parts + 1] = table.concat({ classifyFence3(1, 3) }, ",")
    parts[#parts + 1] = table.concat({ sweepPrefix4(6, 5) }, ",")
    parts[#parts + 1] = table.concat({ sweepPrefix4(5, 9) }, ",")
    parts[#parts + 1] = table.concat({ classifyChunk5(2, 3) }, ",")
    parts[#parts + 1] = table.concat({ classifyChunk5(12, 8) }, ",")
    parts[#parts + 1] = table.concat({ mergeChunk6(4, 7) }, ",")
    parts[#parts + 1] = table.concat({ mergeChunk6(9, 4) }, ",")
    parts[#parts + 1] = table.concat({ resolveFrame7(9, 9) }, ",")
    parts[#parts + 1] = table.concat({ resolveFrame7(10, 2) }, ",")
    parts[#parts + 1] = table.concat({ auditFence8(10, 5) }, ",")
    parts[#parts + 1] = table.concat({ auditFence8(9, 6) }, ",")
    parts[#parts + 1] = table.concat({ routeSymbol9(9, 7) }, ",")
    parts[#parts + 1] = table.concat({ routeSymbol9(2, 9) }, ",")
    parts[#parts + 1] = table.concat({ settlePrefix10(10, 6) }, ",")
    parts[#parts + 1] = table.concat({ settlePrefix10(1, 4) }, ",")
    parts[#parts + 1] = table.concat({ scoreSeq11(11, 9) }, ",")
    parts[#parts + 1] = table.concat({ scoreSeq11(11, 7) }, ",")
    parts[#parts + 1] = table.concat({ classifySlice12(0, 8) }, ",")
    parts[#parts + 1] = table.concat({ classifySlice12(3, 7) }, ",")
    return table.concat(parts, " ")
end

print(selftest())
return { selftest = selftest, resolveSeq1 = resolveSeq1, foldPayload2 = foldPayload2, classifyFence3 = classifyFence3, sweepPrefix4 = sweepPrefix4, classifyChunk5 = classifyChunk5, mergeChunk6 = mergeChunk6, resolveFrame7 = resolveFrame7, auditFence8 = auditFence8, routeSymbol9 = routeSymbol9, settlePrefix10 = settlePrefix10, scoreSeq11 = scoreSeq11, classifySlice12 = classifySlice12 }
