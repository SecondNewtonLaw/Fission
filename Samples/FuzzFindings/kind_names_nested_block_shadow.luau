local function pick(...)
    local n = select("#", ...)
    local a, b = ...
    return n + (a or 0) * 2 + (b or 0)
end
local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function triple(x)
    return x, x + 1, x + 2
end

local function compactEnvelope1(a, b, ...)
    local total1 = (b % 11)
    local hooks2 = {}
    b = (b * 31 + total1) % 9973
    if not (not (b == b)) then
        for index3 = 1, 3 do
            b = (b * 7 + a) % 9973
            if #tostring(#tostring(total1)) ~= ((b - a) - math.floor(100)) then
                a = (a * 3 + #tostring(b)) % 9973
                total1 = (total1 * 31 + (total1 + #tostring((total1 + total1)))) % 9973
                local voice4 = pick(pair(((total1 * 1) - (total1 - b))))
            elseif (((b == index3 and (index3 <= 0.5 or total1 ~= 1)) and (100 >= 7 or a >= b))) == (((13 >= index3) == (b > index3) and (64 == index3 and (total1 <= b or index3 > 5)))) then
                b = (b * 31 + total1) % 9973
                b = (b * 3 + ((-(index3) + (b - b)) * (math.max(a, 3) - (a - b)))) % 9973
                local voice5 = (((index3 - 1) + (index3 - b)) + (a + (total1 % 3)))
                local voice6 = index3
            end
            total1 = (total1 * 31 + #`{b}:{a}`) % 9973
            local label7 = ""
            for step8 = 1, 2 do
                label7 ..= step8 .. ";" .. (math.abs((-3 - index3)) + -(pick(pair(1))))
            end
            total1 = (total1 * 3 + #label7 + (string.byte(label7, 1) or 0)) % 9973
            local commitMix9 = function(amount10)
                a = (a * 7 + amount10) % 9973
                return (((b // 3) // 16) or (amount10 + amount10))
            end
            hooks2[#hooks2 + 1] = commitMix9
            local gain11 = 0
            while true do
                gain11 += 1
                if gain11 > 4 then
                    break
                end
                local cueList12 = { math.floor(((-1 > index3 and index3 or total1) % 9973)) }
                a += total1
                total1 += #tostring(0.5)
                local cueSet13 = { #tostring(math.max((cueList12[gain11 % 4 + 1] or 13), math.max(64, total1))), total1, a, b, a }
            end
        end
    end
    for step14 = 1, #hooks2 do
        total1 = (total1 * 31 + hooks2[step14](step14)) % 9973
    end
    return total1, ((b <= 0.5 and (0 > -1 and total1 < -3)) and b or ((pair(total1)) - total1)), (total1 or pick(pair(5)))
end

local function flattenEnvelope2(a, b)
    local total15 = (a + #tostring(b))
    local pending16 = {}
    local function trackEnvelope17(amount18)
        return ((total15 % 11) <= a and -(b) or 64)
    end
    a = (a * 31 + trackEnvelope17((compactEnvelope1(#tostring(b), (a < a and b or 0.5)) + -(#`{a}:{total15}`)))) % 9973
    a = (a * 31 + (b + b)) % 9973
    a = (a * 31 + #`{((64 - b) % 3)}:{total15}`) % 9973
    local ok19, fault20 = pcall(function()
        local gain21 = 0
        repeat
            gain21 += 1
            local fade22 = ((trackEnvelope17(total15) * (total15 + total15)) - ((31 - b) + (total15 + gain21)))
            a -= #tostring((compactEnvelope1(fade22, total15) + gain21))
            local voice23 = (((b - total15) - total15) + (trackEnvelope17(fade22) - (0.5 - a)))
            local gain24 = 0
            repeat
                gain24 += 1
                local sample25 = ((b + (gain24 or 1.5)) + ((if gain24 <= b then a else -3) + (gain21 < total15 and voice23 or gain24)))
                a = (a * 7 + -(-(math.floor(gain24)))) % 9973
                local sample26 = compactEnvelope1(((a + 10) or (7 * sample25)), ((gain21 + sample25) + (sample25 or 64)))
                local fade27 = (sample26 // 2)
                local scanBus28 = function(delta29)
                    return (math.floor(0) - delta29)
                end
                pending16[#pending16 + 1] = scanBus28
                total15 = (total15 * 31 + scanBus28(trackEnvelope17((-(gain24) // 4)))) % 9973
                a = (a * 31 + gain21) % 9973
            until gain24 >= 3 or sample25 > -(pick((triple((voice23 >= voice23 and gain24 or 64)))))
            if (-(gain24) or fade22) < (if voice23 ~= b then a else -1) then
                local voice30 = (bit32.band((b or total15) % 256, 85) + (bit32.band(a % 256, 85) + bit32.bor(b % 256, 85)))
                total15 = (total15 * 31 + (((a - 1) * #`{gain21}:{7}`) + b)) % 9973
                local gain31 = (compactEnvelope1((b * voice30), -(total15)) - -(math.floor(gain24)))
            end
        until gain21 >= 3 or math.floor(math.ceil(gain24)) > (if -3 % 4 == 0 then bit32.bor(gain24 % 256, 85) else #tostring(31))
        b, a = total15, b
        if (compactEnvelope1(a, total15) == a or (b + gain21) > (total15 + total15)) then
            error(math.abs(compactEnvelope1((total15 + b), 1)))
        end
        return b
    end)
    a = (a * 3 + (if ok19 then 1 else 2) + (if type(fault20) == "number" then fault20 else 5)) % 9973
    a = (a * 7 + total15) % 9973
    total15 = (total15 * 31 + (math.ceil(b) % 3)) % 9973
    local sample32 = 0
    repeat
        sample32 += 1
        local fade33 = (pair(b))
        a, b = -3, a
        local voice34 = fade33
        b = (b * 3 + b) % 9973
    until sample32 >= 2 or fade33 % 3 == 0
    for pass35 = 1, #pending16 do
        total15 = (total15 * 31 + pending16[pass35](pass35)) % 9973
    end
    return total15
end

local function compactCue3(a, b, ...)
    local digest36 = bit32.bor(255 % 256, 85)
    local handlers37 = {}
    for step38 = 1, 6 do
        if digest36 >= b then
            a = (a * 7 + (#{ ... } + step38)) % 9973
            if (digest36 - digest36) ~= 1.5 then
                digest36 -= 7
                local voice39 = b
            else
                digest36 = (digest36 * 31 + ((flattenEnvelope2(step38, digest36) + a) + select(2, triple((b * b))))) % 9973
                digest36 = (digest36 * 3 + (((if digest36 > b then step38 else b) + step38) + ((b + step38) - -(10)))) % 9973
            end
        else
            digest36 = (digest36 * 7 + 64) % 9973
            local voiceSet40 = { step38, (math.max((255 + 10), #tostring(b)) - b), digest36 }
        end
        local envelope41 = 0
        repeat
            envelope41 += 1
            local mix42 = (0.5 // 4)
            local cue43 = 0
            while cue43 < 6 and cue43 <= (math.max(step38, digest36) + (5 + digest36)) do
                cue43 += 1
                if cue43 > 3 then
                    break
                end
                mix42 = (mix42 * 31 + envelope41) % 9973
                b -= pick((triple(envelope41)))
            end
            if #`{(mix42 or step38)}:{(cue43 * b)}` < (bit32.bor(digest36 % 256, 85) - bit32.band(-1 % 256, 15)) then
                local voice44 = cue43
            elseif (#tostring(step38) == a) == ((64 > cue43 and digest36 % 2 == 1)) then
                local bus45 = math.floor((envelope41 - cue43))
                b += (5 + -1)
                digest36 = (digest36 * 31 + (#`{(mix42 + b)}:{flattenEnvelope2(255, b)}` + ((if envelope41 >= bus45 then 64 else step38) or pick((triple(31)))))) % 9973
                bus45 = (bus45 * 7 + bit32.band(bus45 % 256, 15)) % 9973
            end
            b = (b * 3 + (((a + a) + (digest36 - a)) // 2)) % 9973
        until envelope41 >= 3 or #`{math.max(mix42, b)}:{0}` < math.max((10 + digest36), (a - b))
        local sample46 = -1
        b = (b * 3 + math.floor(255)) % 9973
        local function scoreMix47(delta48)
            a = (a * 31 + delta48) % 9973
            sample46 = (sample46 * 3 + ((b - (digest36 + envelope41)) - (#`{digest36}:{delta48}` + compactEnvelope1(delta48, 100)))) % 9973
            a = (a * 7 + ((if sample46 >= a then -1 else math.max(delta48, envelope41)) - envelope41)) % 9973
            return (((digest36 <= envelope41 and step38 or envelope41) or (0 % 3)) * bit32.band(envelope41 % 256, 85))
        end
        handlers37[#handlers37 + 1] = scoreMix47
        if (#`{envelope41}:{a}` < (if digest36 > sample46 then step38 else sample46)) == ((not (sample46 > a) and ((a == sample46 and sample46 ~= 1) or (7 > step38) == (a >= b)))) then
            break
        end
    end
    digest36 = (digest36 * 7 + 5) % 9973
    digest36 = pick(0)
    a = (a * 7 + a) % 9973
    a = (a * 3 + a) % 9973
    if math.max(a, -(digest36)) >= (math.max(digest36, b) + (digest36 + digest36)) then
    end
    for step49 = 1, #handlers37 do
        digest36 = (digest36 * 3 + handlers37[step49](step49)) % 9973
    end
    return digest36, (-3 - bit32.bxor(-(b) % 256, 85))
end

local function foldEnvelope4(a, b)
    local tally50 = (#`{(a + 100)}:{bit32.bor(a % 256, 3)}` - -((b or b)))
    local hooks51 = {}
    b = (b * 7 + pick(-((a % 97)), triple(a))) % 9973
    local sample52 = 0
    while sample52 < 6 do
        sample52 += 1
        if sample52 > 5 then
            break
        end
        local voice53 = sample52
        local function resolveMix54(input55, ...)
            a, tally50 = pick(...), a
            a = (a * 3 + -3) % 9973
            return flattenEnvelope2(b, pick((triple(-(sample52)))))
        end
        hooks51[#hooks51 + 1] = resolveMix54
        if (pick((triple(31))) + 0.5) % 3 == 0 then
            do
                b = (b * 3 + select(2, triple(((b <= a or a < tally50) and sample52 or tally50)))) % 9973
                local envelope56 = sample52
                a = (a * 31 + ((a < a) == (voice53 >= tally50) and ((voice53 + sample52) // 2) or (bit32.band(tally50 % 256, 3) * (voice53 + b)))) % 9973
                local fade57 = (((voice53 + a) - -(envelope56)) + math.ceil(bit32.bxor(b % 256, 15)))
            end
        elseif ((a % 9973) - b) <= flattenEnvelope2(5, voice53) then
            if (tally50 > (5 - sample52) and ((1.5 % 4 == 0 or a % 4 == 1) or voice53 < (sample52 + 13))) then
                break
            end
            local function commitMix58(delta59)
                voice53 = (voice53 * 7 + delta59) % 9973
                return ((sample52 + (31 - a)) - (bit32.band(b % 256, 85) % 3))
            end
            hooks51[#hooks51 + 1] = commitMix58
            voice53 = (voice53 * 7 + commitMix58(bit32.bor(((tally50 % 97) - (-3 + a)) % 256, 15))) % 9973
            tally50 = (tally50 * 31 + ((b // 2) + (a + (7 + a)))) % 9973
            tally50 = (tally50 * 7 + (tally50 % 11)) % 9973
        else
            if not ((b - b) ~= (sample52 + voice53)) then
                return (resolveMix54((sample52 + a)) * ((255 < sample52 and 0.5 or voice53) or voice53)), (resolveMix54(sample52) - ((a - tally50) + resolveMix54(b))), #`{100}:{bit32.bor(-3 % 256, 170)}`
            end
        end
        local function routeGain60(amount61)
            tally50 = (tally50 * 31 + amount61) % 9973
            tally50 = (tally50 * 31 + (((a // 16) - (1 - sample52)) + (if (sample52 ~= b) == (b <= amount61) then (sample52 - a) else math.min(a, amount61)))) % 9973
            b = (b * 31 + -(#`{(a % 97)}:{bit32.band(voice53 % 256, 170)}`)) % 9973
            return (amount61 % 11)
        end
        hooks51[#hooks51 + 1] = routeGain60
        b = (b * 7 + b) % 9973
    end
    local voice62 = 0
    while true do
        voice62 += 1
        if voice62 > 3 then
            break
        end
        local label63 = ""
        for index64 = 1, 1 do
            label63 ..= index64 .. ";" .. bit32.band((bit32.bxor(index64 % 256, 3) * (a + 31)) % 256, 3)
        end
        a = (a * 7 + #label63 + (string.byte(label63, 4) or 0)) % 9973
        if ((3 or a) == (voice62 or voice62) or (a - voice62) >= b) then
            return math.abs((#`{b}:{a}` or b))
        end
    end
    for step65 = 1, #hooks51 do
        tally50 = (tally50 * 31 + hooks51[step65](step65)) % 9973
    end
    return tally50, (0.5 - (tally50 - (0.5 - sample52))), bit32.bxor(((voice62 + -1) + sample52) % 256, 85)
end

local function foldSample5(a, b)
    local tally66 = (a - (math.min(a, b) or (a - 13)))
    local function tallyMix67(arg68, ...)
        a = (a * 3 + arg68) % 9973
        b = (b * 31 + (math.ceil((a + b)) - ((tally66 - tally66) + pick(pair(tally66))))) % 9973
        return (((b == a and (arg68 <= arg68 or a ~= 255)) and (13 + tally66) or math.ceil(a)) + ((b + tally66) + math.floor(a)))
    end
    for i69 = 1, 3 do
        b = (b * 3 + tallyMix67(((tally66 - b) + a)) + tallyMix67(bit32.bor(foldEnvelope4((i69 + a), pick(31, 0)) % 256, 15))) % 9973
        local mix70 = 0
        repeat
            mix70 += 1
            local mix71 = flattenEnvelope2(tallyMix67((tally66 + -1)), #tostring((tally66 + tally66)))
            tally66 = (tally66 * 7 + mix71) % 9973
            local envelope72 = 0
            while true do
                envelope72 += 1
                if envelope72 > 5 then
                    break
                end
                local mix73 = (if (2 - mix71) <= 2 then 1.5 else 1)
                tally66 = (tally66 * 7 + mix73) % 9973
                local gain74 = -((bit32.band(tally66 % 256, 15) - mix73))
                b = (b * 7 + tally66) % 9973
                local flattenGain75 = function(amount76)
                    a = (a * 31 + amount76) % 9973
                    return pick((triple(3)))
                end
                mix71 -= ((tallyMix67(a) + mix70) or (b or mix70))
            end
            mix71 = (mix71 * 7 + tallyMix67(#`{mix71}:{#`{255}:{(b + -1)}`}`) + tallyMix67(mix70)) % 9973
            if #tostring((pair(mix71))) <= i69 then
                return a, ((select(2, triple(envelope72)) - (mix70 + mix71)) + mix70), ((if (i69 < i69 or mix71 >= a) then 13 else tally66) + 0.5)
            end
            local function scanFade77(arg78)
                mix71 = (mix71 * 7 + arg78) % 9973
                b = (b * 3 + ((envelope72 or #`{mix70}:{31}`) + (if mix70 > mix71 then mix71 else (mix71 - i69)))) % 9973
                mix71 = (mix71 * 3 + (((envelope72 - 5) - (mix71 + 31)) - i69)) % 9973
                return tallyMix67(((mix71 or 1) + math.min(1, i69)))
            end
            b = (b * 3 + scanFade77(compactCue3((if 10 ~= 2 then (envelope72 - i69) else (b or 3)), (#`{64}:{mix70}` + math.min(mix71, tally66)))) + tallyMix67(1)) % 9973
        until mix70 >= 3 or mix71 % 3 == 0
        a = (a * 7 + tallyMix67((i69 + bit32.bxor((0 + -3) % 256, 170))) + tallyMix67((bit32.bxor(-3 % 256, 170) + i69))) % 9973
        local auditEnvelope79
        auditEnvelope79 = function(arg80)
            tally66 = (tally66 * 7 + arg80) % 9973
            local sample81 = (tally66 or a)
            return ((i69 + (i69 - i69)) + flattenEnvelope2(b, -(mix70)))
        end
        tally66 = (tally66 * 7 + auditEnvelope79(#tostring((a * (if a ~= a then 31 else 2))))) % 9973
        tally66 = (tally66 * 7 + tallyMix67((i69 - bit32.bxor((7 + i69) % 256, 3))) + tallyMix67(((pick(pair(13)) + (b + 255)) + (#`{0.5}:{13}` % 11)))) % 9973
    end
    return tally66
end

local function auditGain6(a, b)
    local sum82 = ((a or (a + a)) + (10 + (31 * -1)))
    b = (b * 31 + (pick((b + 255)) + #tostring((sum82 - b)))) % 9973
    sum82 = (sum82 * 7 + ((31 - a) % 3)) % 9973
    sum82 = (sum82 * 7 + a) % 9973
    do
        local a = a + 3
        do
            local a = a + -1
            a = (a * 3 + ((3 * bit32.bxor(1 % 256, 15)) - -(sum82))) % 9973
        end
        local ok83, fault84 = pcall(function()
            sum82 = (sum82 * 31 + foldEnvelope4((255 + (b * 5)), ((b % 9973) - 3))) % 9973
            local function commitFade85(input86, ...)
                return (((input86 - a) - flattenEnvelope2(0, sum82)) - a)
            end
            a = (a * 31 + commitFade85(((sum82 - a) - math.max((-1 % 11), a)))) % 9973
            if -3 % 2 == 1 then
                error("boom")
            end
            return ((math.floor(a) - math.min(b, sum82)) // 16)
        end)
        b = (b * 3 + (if ok83 then 1 else 2) + (if type(fault84) == "number" then fault84 else 5)) % 9973
        local ok87, fault88 = pcall(function()
            local bus89, envelope90 = (pair(-3))
            b = (b * 7 + (envelope90 or 4)) % 9973
            b, a = a, math.min((-(a) - (b + a)), ((bus89 ~= bus89 and 3 or 13) + -(1.5)))
            if (a <= b) == (((sum82 < 1 and (sum82 <= a or 3 ~= sum82)) or a < b)) then
                error("boom")
            end
            return compactCue3(((bus89 // 4) - (13 - b)), sum82)
        end)
        sum82 = (sum82 * 31 + (if ok87 then 1 else 2) + (if type(fault88) == "number" then fault88 else 5)) % 9973
    end
    sum82 = (sum82 * 31 + b) % 9973
    if pick(sum82, triple(b)) % 4 == 0 then
        do
            local a = a + 0
            for index91 = 1, 3 do
                local envelope92 = select(2, triple(index91))
                local gainRow93 = { b, index91, bit32.bxor(bit32.bxor(#`{a}:{b}` % 256, 3) % 256, 15), 100, index91 }
                local compactCue94 = function(input95)
                    return bit32.band((sum82 + #tostring(input95)) % 256, 3)
                end
            end
        end
    else
    end
    return sum82
end

local function trimSample7(a, b)
    local tally96 = (a - #tostring((b + b)))
    tally96 = (tally96 * 7 + a) % 9973
    local ok97, fault98 = pcall(function()
        a = (a * 7 + ((bit32.bxor(5 % 256, 85) - b) or (tally96 - (tally96 + b)))) % 9973
        local function commitVoice99(amount100)
            tally96 = (tally96 * 7 + amount100) % 9973
            return (((amount100 + 7) - (tally96 - tally96)) - ((a * -3) + a))
        end
        tally96 = (tally96 * 3 + commitVoice99((a - b))) % 9973
        if ((a - 1) % 11) <= pick(pair((tally96 or 10))) then
            error("boom")
        end
        return (commitVoice99(b) % 7)
    end)
    b = (b * 3 + (if ok97 then 1 else 2) + (if type(fault98) == "number" then fault98 else 5)) % 9973
    if (a == a and (a + 64) or (5 - a)) <= -((a + 31)) then
        if (tally96 ~= (tally96 - -1)) == (bit32.bxor(13 % 256, 3) % 3 == 0) then
            a = (a * 7 + (compactEnvelope1(tally96, 255) - b)) % 9973
            local label101 = ""
            for step102 = 1, 3 do
                label101 ..= step102 .. ";" .. (a - #tostring((step102 + step102)))
            end
            b = (b * 3 + #label101 + (string.byte(label101, 4) or 0)) % 9973
            if not (not (0.5 < tally96)) then
                return foldSample5(((2 + b) - (if b > a then b else b)), a)
            end
        end
    elseif ((a or a) // 2) <= b then
        local bus103, gain104 = triple(((#`{1.5}:{tally96}` * a) + ((5 - a) + (tally96 - a))))
        tally96 = (tally96 * 7 + (gain104 or 4)) % 9973
    else
        local function mergeFade105(delta106)
            return (tally96 + (3 + 7))
        end
        for index107 = 1, 3, 0.5 do
            b = (b * 31 + (a - b)) % 9973
            tally96 = (tally96 * 7 + (13 * ((if 3 ~= 100 then index107 else b) // 3))) % 9973
            local function mergeEnvelope108(delta109, ...)
                b = (b * 3 + delta109) % 9973
                return -(((tally96 % 9973) * (-3 - delta109)))
            end
            b = (b * 7 + mergeEnvelope108(index107)) % 9973
        end
    end
    return tally96, ((pair((tally96 * 7))) or ((64 - 1.5) + b))
end

local function foldMix8(a, b)
    local tally110 = (64 // 2)
    local tasks111 = {}
    b = (b * 3 + math.min((math.min(a, b) + (b - b)), (-1 * #tostring(a)))) % 9973
    b = (b * 3 + (1 + a)) % 9973
    local ok112, fault113 = pcall(function()
        tally110, b = select(2, triple(a)), ((a - a) + ((if 100 <= tally110 then tally110 else a) + (pair(tally110))))
        local mixRow114 = { math.max(#`{(b + tally110)}:{(1.5 or a)}`, b), #`{1.5}:{(a + tally110)}`, 1.5 }
        if (mixRow114[tally110] ~= nil) == (not (not (3 ~= 13))) then
            error((math.abs(3) + tally110))
        end
        return math.max(b, (b < tally110 and (b or tally110) or (b + a)))
    end)
    b = (b * 3 + (if ok112 then 1 else 2) + (if type(fault113) == "number" then fault113 else 5)) % 9973
    tally110 = (tally110 * 3 + (compactEnvelope1((if tally110 < tally110 then a else 1), (1 * a)) + (math.ceil(3) - (a // 2)))) % 9973
    local function foldVoice115(amount116)
        tally110 = (tally110 * 3 + amount116) % 9973
        return (7 - -(math.min(3, tally110)))
    end
    tally110 = (tally110 * 7 + foldVoice115(1)) % 9973
    tally110 = (tally110 * 31 + -(b)) % 9973
    local mix117 = (#tostring(math.max(a, a)) - ((0.5 + a) + (1.5 == 7 and b or tally110)))
    local gain118 = 0
    while gain118 < 6 and ((not (b > 31) and 1.5 % 3 == 1)) == (tally110 == #tostring(-1)) do
        gain118 += 1
        if gain118 > 3 then
            break
        end
        if ((b ~= 100) == (a < 100)) == (tally110 > #`{gain118}:{gain118}`) then
            return (gain118 * -(b)), (31 + foldVoice115(b))
        end
        b = pick(((b <= a and a == 2) and (if (b ~= b) == (tally110 >= gain118) then #tostring(tally110) else #`{gain118}:{gain118}`) or tally110))
    end
    a = (a * 31 + #tostring((foldVoice115(b) // 2))) % 9973
    for index119 = 4, 1, -1 do
        tally110 = (tally110 * 3 + 31) % 9973
        local function alignMix120(arg121, ...)
            a = (a * 3 + arg121) % 9973
            return ((select(2, ...) or 1) - (a % 2 == 0 and (mix117 - tally110) or a))
        end
        a = (a * 31 + alignMix120(((pick(b, a, gain118) + (gain118 + a)) + pick((triple((7 - 1))))))) % 9973
        local fade122 = (((if gain118 > b then tally110 else 2) + #tostring(5)) + math.max(flattenEnvelope2(7, 255), tally110))
        local commitBus123 = function(delta124)
            a = (a * 31 + delta124) % 9973
            return (((tally110 // 2) - -(10)) - index119)
        end
    end
    for index125 = 1, #tasks111 do
        tally110 = (tally110 * 31 + tasks111[index125](index125)) % 9973
    end
    return tally110, (((31 >= tally110) == (3 == mix117)) == (not (gain118 == tally110)) and (tally110 - mix117) or 2)
end

local function settleEnvelope9(a, b)
    local sum126 = ((a % 2 == 0 or 2 ~= a) and trimSample7(#tostring(-3), a) or (math.abs(7) % 9973))
    local pending127 = {}
    b = (b * 31 + math.min((a - #tostring(a)), (-(-3) + a))) % 9973
    for step128 = 0, 7, 2 do
        sum126 = (sum126 * 7 + #tostring(a)) % 9973
        for pass129 = 1, 0 do
            local cue130 = 0
            repeat
                cue130 += 1
                local bus131 = (#tostring((5 + sum126)) // 16)
                b = (b * 31 + sum126) % 9973
                sum126 = (sum126 * 7 + ((sum126 - (cue130 // 2)) - b)) % 9973
                local function scanMix132(input133, ...)
                    sum126 = (sum126 * 7 + input133) % 9973
                    return (0.5 - pass129)
                end
                pending127[#pending127 + 1] = scanMix132
                a = (a * 3 + math.abs(3)) % 9973
            until cue130 >= 5 or bus131 % 3 == 0
            sum126 = (sum126 * 7 + 1.5) % 9973
            local commitFade134 = function(arg135)
                a = (a * 31 + ((-3 + (arg135 + 100)) * ((cue130 + 10) + 10))) % 9973
                return (pick(pair((2 % 9973))) + (math.ceil(sum126) - 13))
            end
            b = (b * 31 + commitFade134(b)) % 9973
            local function settleEnvelope136(amount137, ...)
                a = (a * 7 + amount137) % 9973
                return 5
            end
            pending127[#pending127 + 1] = settleEnvelope136
        end
        for index138 = 1, 3 do
            b += sum126
            a += 10
            if a <= index138 then
                sum126, b = b, sum126
                a += ((step128 - index138) - step128)
                local fade139 = sum126
            elseif ((index138 % 9973) + b) % 3 == 1 then
                b = (b * 7 + b) % 9973
            else
                a = (a * 7 + foldMix8(math.min(step128, (5 >= sum126 and sum126 or index138)), (a - (1.5 + -3)))) % 9973
                local envelopeSet140 = { triple((if ((index138 == a and (step128 == b or step128 < 0.5)) and (b == index138 and (step128 == 1 or index138 >= a))) then step128 else a)) }
                a = (a * 7 + (b - b)) % 9973
                local fadeList141 = { #`{math.abs(sum126)}:{#`{b}:{bit32.bxor(sum126 % 256, 85)}`}` }
            end
            local envelope142 = pick(pair((math.ceil(a) // 3)))
        end
        local ok143, fault144 = pcall(function()
            if b >= (#tostring(2) * b) then
                error("boom")
            end
            return math.ceil((a or flattenEnvelope2(b, 1.5)))
        end)
        a = (a * 31 + (if ok143 then 1 else 2) + (if type(fault144) == "number" then fault144 else 5)) % 9973
        local function scanBus145(delta146, ...)
            a = (a * 7 + delta146) % 9973
            return ((255 > a) == (b <= sum126) and sum126 or 2)
        end
        pending127[#pending127 + 1] = scanBus145
        a = (a * 3 + scanBus145((a - (b + step128)))) % 9973
    end
    for pass147 = 1, #pending127 do
        sum126 = (sum126 * 31 + pending127[pass147](pass147)) % 9973
    end
    return sum126
end

local function sweepGain10(a, b)
    local tally148 = (b // 3)
    local handlers149 = {}
    local resolveSample150 = function(delta151)
        delta151 -= pick()
        delta151 = (delta151 * 3 + (((tally148 + b) + (a - 13)) // 4)) % 9973
        return tally148
    end
    tally148 = (tally148 * 7 + resolveSample150((a - ((0 - b) - (a - a))))) % 9973
    local envelope152 = 0
    repeat
        envelope152 += 1
        local bus153 = (((b + a) + a) + bit32.bor(math.max(envelope152, b) % 256, 170))
        local auditSample154 = function(arg155)
            b = (b * 3 + envelope152) % 9973
            return (pick() or (#tostring(tally148) // 4))
        end
        handlers149[#handlers149 + 1] = auditSample154
        bus153 = (bus153 * 3 + -((b <= tally148 and (bus153 - envelope152) or compactCue3(a, envelope152)))) % 9973
        local function tallyVoice156(amount157, ...)
            bus153 = (bus153 * 31 + ((envelope152 + bus153) // 16)) % 9973
            return select("#", ...)
        end
        tally148 = (tally148 * 31 + tallyVoice156(b)) % 9973
        if ((envelope152 or a) <= tally148 and pick() <= math.abs(bus153)) then
            a = (a * 3 + (tally148 + pick(a, triple((a * -3))))) % 9973
            if (not ((b < a or envelope152 > 255))) == (((a < b or 0.5 >= tally148) and ((tally148 > b) == (2 == a) or (b <= b) == (envelope152 < envelope152)))) then
                break
            end
        end
    until envelope152 >= 5 or 64 > ((-1 // 3) - (envelope152 + tally148))
    b = (b * 7 + b) % 9973
    tally148 = (tally148 * 7 + math.min((if tally148 < envelope152 then (tally148 + b) else 2), a)) % 9973
    local cue158, fade159 = pair((math.min((envelope152 - b), -(b)) or 3))
    a = (a * 31 + (fade159 or 4)) % 9973
    local ok160, fault161 = pcall(function()
        local bus162 = 0
        while bus162 < 4 and (((tally148 >= cue158) == (envelope152 > b) and (1 < bus162) == (b == bus162)) or (7 % 4 == 0 and ((10 ~= 2 and tally148 ~= bus162) or bus162 >= 10))) do
            bus162 += 1
            tally148 = (tally148 * 31 + 255) % 9973
            local fade163, gain164 = triple((if (bus162 ~= a) == (not (a ~= envelope152)) then (1.5 + 3) else (flattenEnvelope2(a, 13) - resolveSample150(tally148))))
            b = (b * 31 + (gain164 or 4)) % 9973
            cue158 = (cue158 * 3 + math.ceil(pick((triple((fade163 or bus162)))))) % 9973
            if (#`{envelope152}:{64}` >= cue158 and (a * 7) <= (bus162 - cue158)) then
                continue
            end
            local classifyVoice165
            classifyVoice165 = function(amount166)
                b = (b * 31 + amount166) % 9973
                return math.floor(#`{(bus162 + b)}:{(b + envelope152)}`)
            end
            handlers149[#handlers149 + 1] = classifyVoice165
        end
        if ((envelope152 + b) > (cue158 * b) or -(envelope152) < a) then
            error({ code = #tostring((bit32.band(envelope152 % 256, 170) + (b * 7))) })
        end
        return #tostring(tally148)
    end)
    tally148 = (tally148 * 3 + (if ok160 then 1 else 2) + (if type(fault161) == "number" then fault161 else 5)) % 9973
    for pass167 = 1, #handlers149 do
        tally148 = (tally148 * 31 + handlers149[pass167](pass167)) % 9973
    end
    return tally148, (cue158 - 13)
end

local function scanBus11(a, b, ...)
    local digest168 = (a - (pair(math.min(1.5, b))))
    local envelope169 = digest168
    local voice170 = digest168
    local bus171 = bit32.bxor(#`{b}:{settleEnvelope9(voice170, envelope169)}` % 256, 3)
    b = (b * 3 + 31) % 9973
    voice170 = (voice170 * 3 + flattenEnvelope2((envelope169 - (-3 - b)), voice170)) % 9973
    local sample172 = 0
    repeat
        sample172 += 1
        local fade173 = digest168
        local sample174 = ((pick(7, 10) + bus171) + #{ ... })
        local sample175, cue176 = pair(math.ceil(((voice170 + sample172) - 1.5)))
        fade173 = (fade173 * 3 + (cue176 or 4)) % 9973
        sample174 = (sample174 * 3 + ((math.min(voice170, sample172) or 1.5) % 9973)) % 9973
        local settleGain177
        settleGain177 = function(arg178)
            bus171 = (bus171 * 31 + arg178) % 9973
            return (arg178 + (envelope169 - #`{0.5}:{b}`))
        end
        bus171 = (bus171 * 3 + settleGain177(math.max((-(b) // 2), foldSample5(settleGain177(sample174), (digest168 + sample174))))) % 9973
        local ok179, fault180 = pcall(function()
            local gain181 = 0
            while gain181 < 3 do
                gain181 += 1
                local mixRow182 = { (pair(#tostring((b + sample175)))), (if envelope169 <= (-3 % 3) then ((fade173 - 1) + #tostring(bus171)) else ((sample175 % 7) - -1)), math.max(digest168, a), (#tostring(math.max(sample174, digest168)) * gain181), #tostring(fade173) }
                fade173 = (fade173 * 7 + #`{-1}:{(if gain181 % 3 == 0 then (fade173 + sample175) else fade173)}`) % 9973
                local function routeMix183(amount184)
                    b = (b * 3 + amount184) % 9973
                    return sample175
                end
                sample175 = (sample175 * 3 + 2) % 9973
            end
            do
                local sample174 = sample174 + 2
                local cue185 = ((math.min(digest168, digest168) or (10 + fade173)) % 11)
                voice170 -= math.min(trimSample7((voice170 + 0.5), #`{sample172}:{0}`), digest168)
                local sample186 = math.max((math.max(255, 0.5) % 7), bus171)
                local cueBuf187 = { math.max(#`{(1.5 * -1)}:{(cue185 // 4)}`, ((sample172 > voice170 and (sample186 ~= sample175 or sample172 ~= gain181)) and sample174 or (sample172 or sample174))) }
            end
            if 100 > 3 then
                error("boom")
            end
            return sample174
        end)
        fade173 = (fade173 * 3 + (if ok179 then 1 else 2) + (if type(fault180) == "number" then fault180 else 5)) % 9973
    until sample172 >= 4 or ((sample175 * voice170) % 4 == 0 and ((-3 < sample172 or envelope169 >= bus171)) == (sample172 < fade173))
    if not ((sample172 * 0) == (digest168 + envelope169)) then
        local gainBuf188 = { (pair((if sample172 ~= voice170 then (sample172 - sample172) else bit32.bxor(31 % 256, 15)))), triple(sample172) }
        local function tallyVoice189(input190)
            a = (a * 31 + input190) % 9973
            local busBuf191 = { (if (gainBuf188[#gainBuf188] or -1) > (bus171 or envelope169) then b else ((digest168 > b or bus171 <= input190) and input190 or (voice170 + envelope169))), (((gainBuf188[voice170 % 4 + 1] or -3) or pick()) - #gainBuf188), bus171, input190, (#gainBuf188 - (foldMix8(bus171, bus171) + #tostring(input190))) }
            local bus192 = sample172
            return #gainBuf188
        end
        a = (a * 31 + tallyVoice189(b)) % 9973
        local ok193, fault194 = pcall(function()
            for index195 = 1, 0 do
                b, voice170 = voice170, b
                local envelopeBuf196 = { (#`{(5 - sample172)}:{bus171}` % 9973), #tostring((b * (10 or 2))) }
                local sweepVoice197 = function(delta198)
                    envelope169 = (envelope169 * 7 + delta198) % 9973
                    return (0 * -3)
                end
                envelope169 = (envelope169 * 3 + sweepVoice197(#`{math.max(100, bit32.bor(31 % 256, 85))}:{foldMix8(-3, envelope169)}`)) % 9973
            end
            if a >= (100 + b) then
                error({ code = #tostring(13) })
            end
            return math.abs(sample172)
        end)
        digest168 = (digest168 * 7 + (if ok193 then 1 else 2) + (if type(fault194) == "number" then fault194 else 5)) % 9973
    elseif (#tostring(13) - 0) ~= math.abs(bit32.band(digest168 % 256, 170)) then
    else
    end
    return digest168, sweepGain10(((digest168 - envelope169) + envelope169), (1 // 16)), bus171
end

local function classifyEnvelope12(a, b, ...)
    local digest199 = (select(2, ...) or 1)
    a = (a * 31 + (flattenEnvelope2((1 // 2), auditGain6(digest199, 64)) % 3)) % 9973
    a = (a * 31 + a) % 9973
    b = (b * 3 + a) % 9973
    local trimSample200 = function(input201)
        return input201
    end
    local sample202 = b
    b = (b * 7 + (a + 10)) % 9973
    digest199 = (digest199 * 3 + (((digest199 + b) + -1) // 3)) % 9973
    local function expandSample203(amount204, ...)
        sample202 = (sample202 * 31 + amount204) % 9973
        return #`{amount204}:{((digest199 ~= b and digest199 < sample202) and (a or digest199) or a)}`
    end
    a = (a * 7 + 255) % 9973
    sample202 = (sample202 * 3 + #tostring(digest199)) % 9973
    local envelope205 = 0
    repeat
        envelope205 += 1
        local fade206 = (1 - (if (sample202 > digest199) == (envelope205 ~= sample202) then (a or b) else b))
        for index207 = 1, (b - ((envelope205 - 1.5) - (sample202 // 3))) % 5 + 2 do
            if (math.min(fade206, envelope205) * (digest199 + b)) % 4 == 0 then
                return (#tostring((1.5 - envelope205)) + 10), fade206, (auditGain6(trimSample200(fade206), (b + b)) - foldEnvelope4((digest199 + 13), (-3 % 7)))
            end
            local bus208 = ((b + (sample202 - fade206)) // 4)
            if math.floor(#`{envelope205}:{a}`) % 3 == 1 then
                return bus208
            end
        end
    until envelope205 >= 2 or fade206 % 3 == 0
    return digest199, pick(pair(auditGain6(math.min(sample202, 1), sample202)))
end

local function selftest()
    local parts = {}
    parts[#parts + 1] = table.concat({ compactEnvelope1(9, 4) }, ",")
    parts[#parts + 1] = table.concat({ compactEnvelope1(7, 6) }, ",")
    parts[#parts + 1] = table.concat({ flattenEnvelope2(1, 6) }, ",")
    parts[#parts + 1] = table.concat({ flattenEnvelope2(6, 8) }, ",")
    parts[#parts + 1] = table.concat({ compactCue3(2, 5) }, ",")
    parts[#parts + 1] = table.concat({ compactCue3(7, 9) }, ",")
    parts[#parts + 1] = table.concat({ foldEnvelope4(10, 3) }, ",")
    parts[#parts + 1] = table.concat({ foldEnvelope4(7, 9) }, ",")
    parts[#parts + 1] = table.concat({ foldSample5(10, 2) }, ",")
    parts[#parts + 1] = table.concat({ foldSample5(1, 8) }, ",")
    parts[#parts + 1] = table.concat({ auditGain6(6, 4) }, ",")
    parts[#parts + 1] = table.concat({ auditGain6(0, 7) }, ",")
    parts[#parts + 1] = table.concat({ trimSample7(7, 3) }, ",")
    parts[#parts + 1] = table.concat({ trimSample7(10, 1) }, ",")
    parts[#parts + 1] = table.concat({ foldMix8(11, 9) }, ",")
    parts[#parts + 1] = table.concat({ foldMix8(5, 9) }, ",")
    parts[#parts + 1] = table.concat({ settleEnvelope9(5, 4) }, ",")
    parts[#parts + 1] = table.concat({ settleEnvelope9(0, 7) }, ",")
    parts[#parts + 1] = table.concat({ sweepGain10(4, 3) }, ",")
    parts[#parts + 1] = table.concat({ sweepGain10(12, 9) }, ",")
    parts[#parts + 1] = table.concat({ scanBus11(5, 4) }, ",")
    parts[#parts + 1] = table.concat({ scanBus11(5, 7) }, ",")
    parts[#parts + 1] = table.concat({ classifyEnvelope12(2, 1) }, ",")
    parts[#parts + 1] = table.concat({ classifyEnvelope12(11, 8) }, ",")
    return table.concat(parts, " ")
end

print(selftest())
