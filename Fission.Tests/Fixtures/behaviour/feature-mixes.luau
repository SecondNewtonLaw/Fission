--@ a cell closed by an inlined body, its register taken again before a return inside a loop
local later, box = {}, { sum = 0 }
local fuel = 0
local function step(a, b)
    a = a * 10
    b -= 1
    return a, b
end
local function keep(n)
    local kept = n + 1
    local function add(x)
        kept = kept + x
        return kept
    end
    later[#later + 1] = add
    return kept
end
local function run(n)
    while true do
        fuel -= 1
        if fuel < 0 then break end
        if n then
            box.sum = keep(n) % 997
            local held = box
            return step(n, n)
        end
    end
    box[1 + n % 3] = 5
    return n
end
for k = 0, 3 do
    fuel = 3
    print(run(k), box.sum)
end
for _, g in later do print(g(1), g(1)) end
--@ a list item computed from a call after a named field
local log = {}
local function note(x) log[#log + 1] = x return x end
local function count(v) if type(v) == "number" then return v end return 0 end
local function show(t) print(t[1], t[2], t[3], t.z, #log) end
local function main(a)
    local t = { note((false and (true and 2 or count(log[2])) or #log)), 0.5, z = if a > 2 then 1 else note(2), note(count(a)) }
    show(t)
end
for i = 1, 3 do main(i * 2) end
--@ a variable updated through several steps in a loop and read after it
local calls = 0
local function twice(x) calls = calls + 1 return (x * 2) % 97 end
local function mix(p, q)
    local a, b = p, q
    for k = 1, 3 do
        a = (q + (twice(4) // 5)) % 9973
        a = (a + 11 + (twice(b) + 1)) % 9
        a = (a + (twice(b) + 1)) % 2
    end
    return a
end
print(mix(1, 2), calls)
print(mix(3, -4), calls)
--@ two inlined helpers whose parameters share a name, one chosen by a test
low, high = 0
local function scale(x, y) return (x * y) % 101 end
local function times(x, z) return x * z end
local function run()
    local r = times(((scale(low, 18)) > 5 and high or -2), 9)
    return r
end
print(run())
low, high = 1, 4
print(run())
--@ a function nested in an inlined one uses a value of its caller
local function count(x) if type(x) == "number" then return x end return 0 end
local function show(tag, ...) print(tag, ...) end
local function outer(d)
    local first = function(a)
        local second = function()
            local third = function(...) return count(d), d end
            show("in", third(1))
        end
        return (second(count(a)))
    end
    return 1, (first())
end
print(outer(2))
print(outer("s"))
--@ a loop that ends on a comparison of two calls with side effects
local acc = 0
local function bump(d) acc = (acc + d) % 1009 return acc end
local turns = 0
repeat
    turns += 1
    local co = coroutine.create(function(a) return a end)
until bump((acc - 6) % 1009) > bump(acc) or turns > 40
print("end", acc, turns)
--@ an inlined call given another one's result it never reads
local function early(p)
    for i = 1, 1 do
        return 0.5
    end
    kept = p
end
half = early(early(1))
print(half, kept)
half = early(3) or 0
print(half, kept)
--@ every result of a method call reaches the call around it after an inlined call
local function run(f) return f() end
local one = run(function() return 1 end)
print(("abcabc"):gsub("b", "-"))
print(tostring(12):gsub("%d", "x"))
print((("abcabc"):gsub("b", "-")))
--@ a function declared in an arm and called with a chosen argument
local function check(a, b)
    if a then
        local function pick(q) print("asked", q) end
        local r = (pick(b or 0) or 0)
    end
    return 1
end
print(check(1, 3), check(1), check(nil, 9))
print(pcall(check, true, 1))
--@ a captured function given two new bodies in one arm
local f = function(i) return 1 + i end
if math.pi < 6 then
    function f(a) return 5 end
    function f(b) return 6 end
end
local read = function() return f(1) end
print(read(), f(2))
for k = 1, 3 do
    if k > 1 then
        function f(a) return k end
        function f(b) return f end
    end
    print(k, type(f(1)))
end
--@ a local function given a new body beside a captured one of its name
local f = function(i) return 1 end
for _ = 1, 1 do
    function f(i) return 2 end
end
local g = function() return f(1) end
local function f(x) return f end
function f(x) return 3 end
print(g(), f(0))
do
    local function f(x) return x and f(false) or 7 end
    function f(x) return x and f(false) or 8 end
    print(f(true), g())
end
print(f(0))
--@ roots of zeros below and above zero
local function make(n)
    local z = 0 * n
    return function() return z ^ 0.5, z end
end
print(make(-3)())
print(make(3)())
local function sign(x) return 1 / x < 0 and "below" or "above" end
local list = {}
for i = 1, 4 do list[i] = make(i % 2 == 0 and -i or i)() end
for i = 1, 4 do print(i, sign(list[i])) end
--@ a variable a loop shares with its closures, first given by an inlined call
local function three(x)
    x = x or 0
    if x % 3 == 0 then return x end
    if x % 3 == 1 then return x, 1 end
    return x, 2
end
local function run(n)
    local shared, own, fns = {}, {}, {}
    local a, b = three(1)
    for k = 1, 3 do
        b = k
        fns[#fns + 1] = function() own[k] = shared.x end
        fns[#fns + 1] = function() shared.x, b = b, shared.x end
    end
    for _, fn in ipairs(fns) do fn() end
    print("end", n, shared.x, own[1], own[2], own[3])
end
run(0)
run(-3)
--@ many calls inlined into one statement after another, each leaving early
local total = 0
local function first(a, b, c)
    local kept = (c or 0)
    b = (c or 0)
    for i = 1, 1 do
        total = 9
        if i + b + (c or 0) <= kept or total > kept then return 10 end
    end
    if kept >= 2 - total then return end
    return b + 3 + (c or 0)
end
local function second(a, b, c)
    total = (first(0, total - (c or 0), 4) or 0)
end
local function third(a, b)
    local sum = (a or 0) + (second(nil, total) or 0)
    local n = 0
    while n < 1 and (b or 0) > (a or 0) do
        n = n + 1
        if (second(total, 3, second(b, n, total)) or 0) > 0.5 then return sum, (first(8, second(a, 1, -9), b) or 0) end
    end
    local other = (first(first(n, b, b), total + (b or 0), 0.5) or 0)
    if ((second(sum, 0, 5) or 0) * n) >= (second(second(other, 3, b), second(sum, b, n), 0.5) or 0) then
        return (second(b, 0.5, first(-1, total, total)) or 0), (first(3 + n, 0.5, (b or 0) - n) or 0)
    end
end
local function fourth(a, b, c)
    if (first(0.5, (a or 0) + 8, 7) or 0) == (third(second(total, c, a), (c or 0) + 0.5) or 0) then return end
    return (second(third(c, 0), third(b, b), 7 + (b or 0)) or 0), (third(b) or 0) + total
end
local function run(x, y, z)
    total = total + 1
    local a, b = fourth(second((z or 0) - (y or 0), second((z or 0), (y or 0))), (first((z or 0), -7, (x or 0)) or 0) * 5)
    print("a", a, b)
    local c, d = second((b or 0), (a or 0), fourth(first((x or 0), 0.5, (x or 0)), (x or 0)))
    print("c", c, d)
    total = (third((x or 0), third(0, (z or 0))) or 0)
    total = total + (second(first((x or 0), (z or 0), (b or 0)), -6 + (c or 0)) or 0)
    local e, f = second(fourth((a or 0), (d or 0) * 1, total), third((a or 0), (a or 0)), (c or 0))
    print("e", e, f)
    local g, h = first(first((b or 0), third((y or 0), 6), fourth((x or 0), (e or 0))), second(first((f or 0), 8, (e or 0)), (x or 0), second(nil, (x or 0), (c or 0))))
    print("g", g, h)
    local i, j = second(first((h or 0), third((x or 0), 4), fourth((y or 0), (c or 0))), third((g or 0), (b or 0)), (y or 0))
    print("i", i, j)
    total = total + (first(0.5, (x or 0)) or 0) + (x or 0)
    return total
end
print(run(9, 5, 7), run(2, 2, 5), run(5, -3, 2))
