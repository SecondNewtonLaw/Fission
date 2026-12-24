--@ a test reads the older value of a register its arms fill again
local t, list = { sum = 0 }, {}
local function run(n)
    local v = (n >= n and n) - 1
    v += t.sum
    return 5 < v and n or #list
end
t.sum = 3
for k = 0, 6, 2 do
    print(run(k))
end
--@ arms carry a value through a loop each and end alike
local function arms(c, n)
    local total = 0
    if c then
        for k = 1, n do total = total + k end
        total = total + 100
    else
        for k = 1, n do total = total + k * 2 end
        total = total + 100
    end
    return total
end
for n = 0, 2 do
    print(arms(true, n), arms(false, n))
end
--@ arms carry a value through a while loop and a branch
local function arms(c, n)
    local left = n
    if c == 1 then
        while left > 3 do left -= 3 end
        left = left * 2
    elseif c == 2 then
        repeat left += 5 until left > 9
        left = left * 2
    else
        left = -1
    end
    return left
end
for c = 1, 3 do
    print(arms(c, 0), arms(c, 7))
end
--@ a captured local of a loop's body is stored to where an inner loop breaks
local function run(a, b)
    local kept = {}
    for i = 1, a do
        local p = i
        for j = 1, b do
            if p + j == 3 then
                p = 99
                break
            end
        end
        kept[#kept + 1] = function() p += 1 return p end
    end
    for _, f in kept do print(f(), f()) end
end
run(1, 1)
run(3, 3)
--@ a captured local is stored to twice on the way out of an inner loop
local function run(a, stop)
    local kept = {}
    for i = 1, a do
        local p = i
        while true do
            p += 1
            if p > stop then
                p = 50
                if i == 2 then p = 60 end
                break
            end
        end
        kept[#kept + 1] = function() return p end
    end
    for _, f in kept do print(f()) end
end
run(3, 4)
--@ a captured local each pass writes afresh stays one of its pass
local kept = {}
for i = 1, 3 do
    for j = 1, 2 do
        local p
        if j == i then p = 10 else p = 20 end
        kept[#kept + 1] = function() p += j return p end
    end
end
for _, f in kept do print(f(), f()) end
--@ an inlined search returns past its loop
local function climb(n, cap)
    local last = 0
    local function probe()
        for _, s in n do
            if s > cap then
                return s
            end
            last = s
        end
        return -1
    end
    local r = probe()
    print(cap, r, last)
    return r
end
climb({ 1, 2, 3 }, 100)
climb({ 4, 5, 6 }, 5)
climb({}, 5)
--@ an inlined while and repeat return past their loops
local function up(n, cap)
    local function probe()
        local s = 0
        while s < n do
            s += 1
            if s > cap then return s end
        end
        return -1
    end
    local r = probe()
    print(cap, r)
end
up(3, 100)
up(6, 5)
up(0, 5)
local function down(n, cap)
    local function probe()
        local s = n
        repeat
            s -= 1
            if s < cap then return s end
        until s <= 0
        return "none"
    end
    local first = probe()
    local second = probe()
    print(first, second)
end
down(5, 3)
down(2, -4)
--@ an inlined counter goes on in its loop
local function step(v)
    local r = v
    repeat
        r = r - 3
    until r < 0
    return r
end
local t = { 5, 7 }
local q = step(t[1])
print(q)
local function count(n)
    local steps = 0
    while n > 1 do
        n = n // 2
        steps += 1
    end
    return steps
end
local a = count(t[1] * 4)
local b = count(t[2])
print(a, b, a + b)
--@ a field read that changes a shared local stays ahead of it
local function show(...) print(...) end
local up, other = "a", "same"
local meta = {
    __index = function(_, key) up ..= key return 7 end,
    __add = function() up ..= "+" return 8 end,
}
local n = setmetatable({}, meta)
local function each(o)
    local y = o.k
    show(up, y)
    local z = o + 1
    show(other, z, up)
    local w = o.q
    return up .. w
end
print(each(n))
local y = n.x; show(up, y)
local z = n + 1; show(other, z, up)
local w = n.w; show(w, up)
--@ a shared local called with what changes it
local function A(v) return "A" .. tostring(v) end
local function B(v) return "B" .. tostring(v) end
local pick = A
local meta = { __index = function() pick = B return 7 end }
local function read(o)
    local v = o.k
    local r = pick(v)
    return r
end
print(read({ k = 3 }))
print(read(setmetatable({}, meta)))
print(pick(1))
--@ code two arms share declares what the closures past it hold
local t = { sum = 0 }
local function same(x) return x end
local function run(n)
    t[n] = n
    local s = 1
    while s ~= 5 do
        if s == 1 then
            if n >= 2 then s = 3 else s = 2 end
        elseif s == 2 then
            if n % 2 == 0 then s = 5 else s = 77 end
        elseif s == 77 then
            s += -74
        elseif s == 3 then
            local v = t.sum
            local function twice(q) return q + v end
            if v > 1 then
            else
                while t.sum < 0 do t.sum += 1 end
                local function add(p) return twice(v + p) end
                return add(3)
            end
            s = 5
        end
    end
    return same(n) or 1
end
for k = 0, 3 do
    print(run(k))
end
t.sum = 4
for k = 0, 3 do
    print(run(k))
end
--@ an arm that returns stores to the variable the other arm goes on with
local function run(n)
    local v = if 1 >= n then n else nil
    for _, e in { 4, 7, n } do
        print(v or 0)
        if n ~= e then
            v = if not n then 5 else nil
            return e
        else
            v = 1
        end
        break
    end
    if v then print("a") end
end
for k = 0, 5 do
    print(run(k))
end
--@ every state of a loop leads to its end
local list = { 1, 2 }
local function run(n)
    local s = 181
    while s ~= 225 do
        if s == 181 then
            if #list <= n then
                s = 351
            else
                s = 351
            end
        elseif s == 351 then
            s = 225
        end
    end
    return s
end
print(run(0), run(5))
--@ an inlined parameter computed from the last one is a variable of its own
local later = {}
local function hold(a)
    later[#later + 1] = function(p) return a + p end
    a += 1
    return a + a
end
local function run(n)
    n = hold(n)
    n = hold(n) % 997
    return n
end
for k = 0, 3 do
    print(run(k))
end
for _, g in later do
    print(g(1))
end
--@ an inlined parameter is written afresh in each arm and pass
local later = {}
local function hold(a, b)
    if b then a += 10 end
    later[#later + 1] = function(p) a += p return a end
    a *= 2
    return a
end
local function run(n)
    if n > 1 then
        n = hold(n, true)
        n = hold(n)
    else
        n = hold(n)
    end
    for i = 1, 2 do
        n = hold(n + i, n > 5)
    end
    return n
end
for k = 0, 3 do
    print(run(k))
end
for _, g in later do
    print(g(1), g(2))
end
--@ the arm that goes on sets what the code past an endless one reads
local fuel, list = 0, {}
local function run(n)
    list[#list + 1] = n
    if 5 >= n then
        local s = 34
        while s ~= 188 do
            if s == 34 then
                s += 36
            elseif s == 70 then
                print(5, n)
                n = #list % 997
                fuel -= 1
                if fuel > 0 and 3 < n then
                    s += 0
                else
                    s = 188
                end
            else
                n += n
                s = 188
            end
        end
        return s
    elseif n ~= n then
        local v = not (1 > n or 10 == n)
        return if v then 2 else #list
    end
    repeat
        fuel -= 1
        n = if fuel < 0 then error("spent") else n + 1
    until false
end
for k = 3, 6 do
    fuel = 9
    print(pcall(run, k) and #list)
end
