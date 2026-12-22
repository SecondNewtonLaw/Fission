--@ cf1
local function run()
    local state, x = 1, 0
    local get = function() return x end
    while state ~= 0 do
        if state == 1 then
            x = 5
            state = 2
        elseif state == 2 then
            print(get())
            x = 6
            state = 3
        elseif state == 3 then
            print(get())
            x = 7
            state = 0
        end
    end
    return get
end
print(run()())
local function peekState()
    local state = 1
    local seen = {}
    local peek = function() table.insert(seen, state) end
    while state ~= 0 do
        if state == 1 then
            peek()
            state = 2
        elseif state == 2 then
            peek()
            state = 5
        else
            peek()
            state = 0
        end
    end
    peek()
    return table.concat(seen, ",")
end
print(peekState())
--@ cf2
print((pcall(function()
    local a = {}
    local b = a + 1
end)))
print((pcall(function(x)
    local y = x.z
    local w = y * 2
    return 1
end, {})))
local function run(t)
    local state, n = 1, 0
    while state ~= 0 do
        if state == 1 then
            local junk = t * 3
            n += 1
            state = 2
        else
            state = 0
        end
    end
    return n
end
print(pcall(run, 2))
print((pcall(run, {})))
--@ cf3
local function f(c)
    local z
    if c then z = 0 else z = -0 end
    return 1 / z
end
print(f(true), f(false))
local function g(x)
    if x == 0 then return 1 / x end
    return x
end
print(g(-0), g(0), g(3))
local function run(n)
    local state, z = 1, 0
    while state ~= 0 do
        if state == 1 then
            if n > 0 then z = -0 state = 2 else z = 0 state = 2 end
        elseif state == 2 then
            print(1 / z)
            state = 0
        end
    end
end
run(1) run(0)
local n = 0 / 0
if n < 1 then print("lt") elseif n >= 1 then print("ge") else print("nan") end
for i = 1, 3 do
    local q = i == 2 and 0 / 0 or i
    if q ~= q then print("nan", i) elseif q <= 1 then print("small") else print("big") end
end
--@ cf4
local function run()
    local state, log = 1, {}
    local go = function(v) state = v end
    while state ~= 0 do
        if state == 1 then
            log[#log + 1] = "a"
            state = 2
            go(3)
        elseif state == 2 then
            log[#log + 1] = "b"
            state = 0
        elseif state == 3 then
            log[#log + 1] = "c"
            go(2)
        end
    end
    return table.concat(log)
end
print(run())
local function run2(n)
    local state, total = 1, 0
    local add = function(k) total += k return total end
    while true do
        if state == 1 then
            total = 10
            state = n > 1 and 2 or 3
        elseif state == 2 then
            add(5)
            total = total * 2
            state = 3
        elseif state == 3 then
            total += 1
            print(add(1))
            state = 4
        else
            break
        end
    end
    return total, add(100)
end
print(run2(1)) print(run2(2))
--@ cf5
local function each()
    local out = {}
    local state = 1
    local i = 0
    while state ~= 0 do
        if state == 1 then
            i += 1
            local kept = i * 10
            out[i] = function() kept += 1 return kept end
            state = i < 3 and 1 or 2
        elseif state == 2 then
            out[4] = function() return i end
            i = 99
            state = 0
        end
    end
    i += 1
    return out
end
local o = each()
print(o[1](), o[1](), o[2](), o[3](), o[4]())
local function swap(a, b)
    local t
    local see = function() return a, b, t end
    local s = 5
    while s > 0 do
        if s == 5 then t = a s = 3
        elseif s == 3 then a = b s = 2 print(see())
        elseif s == 2 then b = t s = 0 end
    end
    return see()
end
print(swap(1, 2))
--@ cf6
local function f(a)
    local x = 1
    local get = function() return x end
    if a then x = 2 end
    if a then x = 3 end
    local r = get()
    x = 4
    if not a then x = 5 return r, get() end
    return r, get()
end
print(f(true)) print(f(false))
local function g(n)
    local last = 0
    local peek = function() return last end
    for i = 1, n do
        last = i
        if i == 2 then break end
        last = -i
    end
    local v = peek()
    last = nil
    return v, peek()
end
print(g(0)) print(g(1)) print(g(5))
local function h(x)
    local fs = {}
    repeat
        local y = x
        x -= 1
        fs[#fs + 1] = function() y = y + x return y end
    until y <= 1
    return fs[1](), fs[#fs](), fs[1]()
end
print(h(3))
--@ cf7
local mt = { __add = function(a, b) print("add") return 1 end, __index = function(_, k) print("index", k) return k end, __lt = function() print("lt") return true end }
local o = setmetatable({}, mt)
local function u1() local x = o + 1 local y = o.foo local z = o < o end
u1()
local function u2(c)
    local s = 1
    while s ~= 0 do
        if s == 1 then local x = o + 1 s = 2
        elseif s == 2 then local y = o.bar s = c and 3 or 0
        else local z = o < o s = 0 end
    end
end
u2(true) u2(false)
local function u3() local q = o.a and o.b or o.c return 1 end
print(u3())
--@ lv2a
local f = function() return 1 end
print(g)
g = f
print(g ~= nil, g())
local function mk(flag)
    if flag then
        h = function() return 2 end
    end
end
mk(false)
print(h)
mk(true)
print(h())
--@ lv2b
local function mk(flag)
    local f = function() return flag end
    if flag then
        g2 = f
    end
    print(g2 == nil)
end
mk(false)
mk(true)
local t = setmetatable({}, { __index = function(_, k) return k end })
local function late()
    local a = function() return 7 end
    print(rawget(getfenv(), "g3"))
    t.x = print("before")
    g3 = a
    print(g3())
end
late()
--@ lv3
local function f(t, n)
    for i = 1, n do
        t = { i }
    end
    return t[1]
end
print(f({ 0 }, 3), f({ 7 }, 0))
local function k(t, n)
    while n > 0 do
        n -= 1
        t = { n, t }
        if n == 1 then break end
    end
    return t[1], t[2] and t[2][1]
end
print(k({ 5 }, 4))
print(k({ 5 }, 0))
local function r(t)
    repeat
        t = { x = (t.x or 0) + 1 }
    until t.x > 3
    return t.x
end
print(r({}))
--@ lv6
local function a(n)
    local fs = {}
    for i = 1, n do
        local v = i * 2
        if v > 2 then
            fs[#fs + 1] = function() v += 1 return v end
        end
        local w = v + 1
        fs[#fs + 1] = function() return w end
    end
    return fs
end
for _, f in a(3) do print(f(), f()) end
local function b(x)
    local r
    do
        local c = x + 1
        r = function() c += 1 return c end
    end
    local d = x * 2
    local s = function() return d end
    d += 1
    return r, s
end
local r, s = b(4)
print(r(), r(), s())
--@ cells
local function counters(n)
    local out = {}
    for i = 1, n do
        local c = i
        out[#out + 1] = function(d) c += d or 1 return c end
        if i % 2 == 0 then
            local c2 = c * 100
            out[#out + 1] = function() c2 -= 1 return c2, c end
        end
    end
    return out
end
local cs = counters(3)
print(cs[1](), cs[1](5), cs[2](), cs[3](), cs[2](), cs[3](), cs[4]())
local function reuse(flag)
    local fns = {}
    do
        local a = 1
        fns.get = function() return a end
        fns.set = function(v) a = v end
        a = 2
    end
    do
        local b = 10
        if flag then b = 20 end
        fns.other = function() b += 1 return b end
    end
    local c = 5
    c += 1
    return fns, c
end
local r, c = reuse(true)
r.set(7) print(r.get(), r.other(), r.other(), c)
local function rec(n)
    local self
    local seen = {}
    self = function(k)
        if k == 0 then return #seen end
        seen[#seen + 1] = k
        return self(k - 1)
    end
    return self(n)
end
print(rec(4))
local function loopsum(t)
    local total = 0
    local add
    for _, v in t do
        local w = v
        add = function() total += w w = 0 end
        add()
        if w ~= 0 then print("bad") end
    end
    add()
    return total
end
print(loopsum({ 1, 2, 3 }))
--@ forever
local function first(list, want)
    local i = 0
    while true do
        i += 1
        local v = list[i]
        if v == nil then return nil, "end" end
        if v == want then return i end
        if v < 0 then
            i += 1
        else
            local k = 0
            while k < v do
                k += 1
                if k == 7 then return "seven", i end
            end
        end
    end
end
print(first({ 1, 2, 3 }, 3)) print(first({ -1, 9, 4 }, 4)) print(first({ 9 }, 4)) print(first({}, 1))
local function drain(q)
    while true do
        local item = table.remove(q)
        if not item then return "empty" end
        if item == "skip" then continue end
        for _, c in { 1, 2, 3 } do
            if c == item then return "hit", c end
        end
        repeat
            item = type(item) == "number" and item - 1 or nil
            if item == 5 then return "five" end
        until not item or item < 4
        if #q > 10 then return "long" end
    end
end
print(drain({ 2, "skip", "x" })) print(drain({ 9 })) print(drain({ "a", "skip" })) print(drain({}))
local function spin(n)
    while true do
        n -= 1
        if n % 3 == 0 then
            if n < 0 then return n end
            print("three", n)
        elseif n < -5 then
            return "low"
        end
        if n < 0 then return "neg", n end
    end
end
print(spin(5)) print(spin(1)) print(spin(0))
local function always(t)
    repeat
        t.n += 1
        if t.n > 3 then return t.n * 2 end
    until false
end
print(always({ n = 0 }))
--@ raise1
local function try(f, ...)
    local ok, err = pcall(f, ...)
    print(ok, ok and err or "raised")
end
try(function(a)
    local s = 1
    while s ~= 0 do
        if s == 1 then
            local junk = a + 1
            s = 2
        elseif s == 2 then
            s = 0
        end
    end
    return "done"
end, nil)
try(function(a)
    local junk = a * 2
    local s = 3
    while s > 0 do
        if s == 3 then junk = a - 1 s = 1
        elseif s == 1 then junk = #a s = 0 end
    end
    return "done"
end, 5)
try(function(a, b)
    local x = a .. b
    local n = 0
    while true do
        n += 1
        local y = -b
        if n > 2 then break end
    end
    return "done"
end, "a", "b")
try(function(t)
    local s = 1
    local v
    while s ~= 0 do
        if s == 1 then v = t.x.y s = 2
        elseif s == 2 then v = nil s = 0 end
    end
    return v
end, {})
local log = {}
local noisy = setmetatable({}, { __add = function() table.insert(log, "add") return 1 end, __len = function() table.insert(log, "len") return 2 end,
    __index = function(_, k) table.insert(log, "index " .. k) return 1 end, __lt = function() table.insert(log, "lt") return true end })
try(function(a)
    local s = 1
    while s ~= 0 do
        if s == 1 then local j = a + 1 s = 2
        elseif s == 2 then local j = #a s = 3
        elseif s == 3 then local j = a.foo s = 4
        elseif s == 4 then local j = a < a s = 0 end
    end
    return "done"
end, noisy)
print(table.concat(log, ","))
--@ spin
local function quiet(limit)
    local flag = limit > 3
    if flag then
        local n = 0
        while flag do
            n += 1
            if n > limit then flag = false end
        end
        return n
    end
    return "skipped"
end
print(quiet(2), quiet(5))
local function guard(t)
    local on = t.on
    while on do
        local x = 1
        on = t.next()
    end
    return t.count
end
local count = 0
print(guard({ on = true, next = function() count += 1 return count < 4 end, count = 7 }), count)
print(guard({ on = false, count = 8 }), count)
--@ zero1
local function f(c)
    local z
    if c then z = 0 else z = -0 end
    local st = 1
    while st ~= 0 do
        if st == 1 then print(1 / z) st = 2
        elseif st == 2 then st = 0 end
    end
    return 1 / z
end
print(f(true), f(false))
local function g(x)
    local st = 1
    while st ~= 0 do
        if st == 1 then
            if x == 0 then print(1 / x, x == 0) st = 2 else st = 0 end
        elseif st == 2 then print(1 / x) st = 0 end
    end
end
g(0) g(-0) g(3)
local function h(x)
    if x == 0 then return 1 / x end
    return x
end
print(h(0), h(-0), h(5))
local function k(x)
    if x ~= 0 then return "other" end
    local y = x
    if y == 0 then return 1 / y end
    return "never"
end
print(k(0), k(-0), k(1))
--@ zero2
local function sign(x) return 1 / x > 0 and "+" or "-" end
local function f(c)
    local z
    if c then z = 0 else z = -0 end
    if 1 / z > 0 then print("plus") else print("minus") end
    return z
end
f(true) f(false)
local function g(x)
    if x == 0 then
        if 1 / x > 0 then return "plus" end
        return "minus"
    end
    return "other"
end
print(g(0), g(-0), g(1))
local function h(c)
    local n
    if c then n = 0 / 0 else n = 5 end
    if n > -1 then print("above") else print("not above") end
    if n < 9 then print("below") else print("not below") end
    if n == n then print("same") else print("not same") end
end
h(true) h(false)
local function k()
    local z = -0
    local st = 1
    while st ~= 9 do
        if st == 1 then
            if z == 0 then st = 2 else st = 3 end
        elseif st == 2 then
            if 1 / z < 0 then print("negative zero") else print("positive zero") end
            st = 9
        else st = 9 end
    end
end
k()
print(sign(0), sign(-0))
