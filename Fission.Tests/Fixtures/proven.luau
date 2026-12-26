--@ the arm that leaves a loop on its last pass has the loop's variables open
return function(p, q)
    for i = 1, 2 do
        if i == 1 then
            local kept = nil
            repeat
                keep(function() kept = step(kept) return kept end)
                for i = 1, 2 do
                end
                kept, i = i, kept
            until i == 1
            keep(function() i = step(i) return i end)
            return kept
        end
    end
end
--@ a variable closures share is one for both ways out of a pass
return function(p, q)
    repeat
        local a, b = two(q)
        if b == 1 then
            keep(function() a = step(a) return a end)
            return 1
        end
        keep(function() a = step(a) return a end)
        a = b
    until more()
    return p, q
end
--@ a shared variable set after the function that reads it was handed out
return function(p, q)
    while more() do
        local a = f(1)
        if q then
            keep(function() return a end)
            return 1
        end
        keep(function() return a end)
        a = 2
    end
end
--@ a loop's own variable set in a loop of its body
return function(p, q)
    local a, b = two(q)
    for k, v in t do
        return 1
    end
    local c = 1
    for k, v in t do
        keep(function() v = step(v) return v end)
        while more() do
            v = k
        end
    end
    return p, q, a, b, c
end
--@ a loop's own variable set and shared in a loop of its body
return function(p, q)
    for k, v in t do
        repeat
            k = 1
            f(v)
            keep(function() k = step(k) return k end)
        until more()
    end
    return p, q
end
--@ a helper that gives one of two values, tested by an endless loop
local function h(p)
    f(p)
    return p and 1 or 2
end
return function(p, q)
    local a = q
    do
        local b = h(a)
        while b do
        end
    end
    return p, q, a
end
--@ a loop in an arm that returns, closures over what is declared before it
return function(p, q)
    for i = 1, 2 do
        if i == 1 then
            local a = nil
            repeat
                keep(function() a = step(a) return a end)
                local b = f(a)
            until b
            return a
        end
        f(i)
    end
    return p, q
end
--@ a method called for an item that is negated
return function(p, q)
    f({ t:m(not f(q)), q }, q)
end
--@ a local set to one of two values by way of itself
return function(p, q)
    local a, b = two(q)
    local c, d = two(b)
    d = if c then d else q
    return d, q
end
--@ a list's second local set in one arm
return function(p, q)
    local a = q
    local b, c = two(a)
    c = (if c then f(1) else c)
    t.k = c
    return p, q, a, b, c
end
--@ a local set in both arms, one with more work
return function(p, q)
    local a = f(p)
    f(1)
    if a then
        a = f(1)
    else
        a = f(1)
        if more() then
            f(1)
        end
        f(1)
    end
    f(1)
    return a, q
end
--@ a parameter that takes nothing before it is stored
local function h(p)
end
return function(p, q)
    q = h(q)
    t.k, t.n = (if q then f(1) else q), two(p)
    return p, q
end
--@ a local named like the one it copies is what the closure takes
return function(p, q)
    local a, b = p, q
    f(1)
    local b = a
    local k = a + 6
    if more() then keep(function() return b end) end
    return k
end
--@ the same with a helper that reads the first
local function h(x) return x + 6 end
return function(p, q)
    local a, b = p, q
    f(1)
    local b = a
    local k = h(a)
    if more() then keep(function() return b end) end
    return k
end
--@ a table made of one of its own items
return function(p, q)
    local v = { p, q }
    v = { v[1] }
    if v[1] ~= nil then
    end
    return v
end
--@ a comparison of two chosen values
return function(p, q)
    if (q.n and p) <= (p and 1 or 2) then f(1) end
end
--@ a function made in one arm of a loop over a table is not there without it
return function(p, q)
    for k, v in t do
        if more() then
            local function once(a) return f(a) end
        end
        f(1)
    end
end
--@ the same behind a comparison
return function(p, q)
    for k, v in t do
        if v == 1 then
            local function once(a) return f(a) end
        end
        f(1)
    end
end
--@ a counted loop left in its first pass takes text for a number
return function(p, q)
    while 1 == 1 do
        for i = step(q), 3 do
            break
        end
        break
    end
    return p, q
end
--@ a counted loop that returns, in a loop
return function(p, q)
    repeat
        if q == 1 then
            for i = 1, 2 do
                return 1
            end
            break
        end
    until q
    return p, q
end
--@ list assignments around blocks with locals named like the outer ones
return function(p, q)
    local a, b, c = p, q, 0
    t.k.z, t.n = (31 + t.k.z), step(1000)
    do local a, b = two(c and two(b)) end
    t.k.z, t.n = select(2, 1, 2, 3), select(2, 1, 2, 3)
    do
        local a = two(nil) .. p
        b = a and b or c
    end
end
--@ a list assignment ahead of a function that takes any number of values
return function(p, q)
    local b, a, c = f(p)
    t.k, t.n = 0, select(2, 1, 2, 3)
    local function all(...) q = select("#", ...) return ... end
    a = all(two(c and 2.5))
    t.k, c = -q, more() and f(f(1000)) or tostring(true)
    return a, b, c
end
--@ a function in a function that both set what is outside
return function(p, q)
    local a, c = 2.5, 0
    for _, e in { 11.5, q } do
        c = 0.5
    end
    local function outer(x)
        local function inner(y)
            q = y
            return q == x
        end
        return inner(x)
    end
    a = outer(c)
    return a, q
end
--@ a table filled in one arm of a loop and shared
return function(p, q)
    while more() do
        local a = (if q == 1 then { q, k = f(q) } else 1)
        q = p[a]
        keep(function() a = step(a) return a end)
    end
end
--@ the second result of a call decides whether an outer loop goes on
return function(p, q)
    repeat
        if q == 1 then
            return q and 1 or 2
        end
        local x, y = two(q)
        repeat
        until y
    until y
    return p
end
--@ a shared variable set on the way out of a later pass
return function(p, q)
    local x = f(p)
    repeat
        if more() then
            x = 1
            return x
        end
        keep(function() return x end)
    until more()
    return q
end
--@ a shared variable set again outside the arm that shared it
return function(p, q)
    local x = f(p)
    if x then
        if more() then
            x = f(1)
            for i = 1, 2 do
                x = f(2)
            end
            keep(function() x = step(x) return x end)
        end
        x = f(4)
    end
    x = f(5)
    return x, q
end
--@ a list with a call at its end, in an operand that a test chooses
return function(p, q)
    repeat
        if q == 1 then
            return ((q and 1 or 2) and ({ q, two(q) })) + f(q)
        end
    until q
end
--@ a call's result against a local set before it
return function(p, q)
    local x = q and (f(q))
    f((f(q)) == x, q)
    return q
end
--@ a local that takes over the register of one set before it decides whether the loop goes on
return function(p, q)
    repeat
        local a = q
        if more() then
            local b = a
            b = 1
        else
            if a == 1 then
                return p.n
            end
            return a
        end
        local c = a
        repeat
        until c == 1
    until c and f(q)
    return q
end
--@ a function that calls itself, in the register of a constant local
return function(p, q)
    while more() do
        local x, y = nil, f(q)
        local function again(a)
            y = again(a)
            return a
        end
        keep(again)
    end
    return p, q
end
--@ a shared variable read before a call that may set it
return function(p, q)
    repeat
        q, p = p, q
        if q then
            q ..= { q, two(q) }
            return q
        end
        keep(function() q = step(q) return q end)
    until q
    return p, q
end
--@ a list built from its own length
return function(p, q)
    local v = { p, q }
    v = { #v, f(q) }
    local n = #v
    v = { v[1], #v, 3 }
    if #v > n then
        return f(v[2]), #v
    end
    return n
end
--@ a call reads the variable one of its results takes the place of
return function(p, q)
    for i = 1, 3 do
        local first, second = p[q](two(f(i) or 0))
        q = second
    end
    local none
    local k, v = f()
    while q do
        k, v = f(k)
    end
end
--@ two locals of one name, one a second name for another local
return function(p, q)
    local a, c = q
    local d = t
    local c = a
    f(-c, d)
    keep(function() return c end)
end
--@ a function made in a loop, in the register of a shared variable after it
return function(p, q)
    local c
    while true do
        if more() then return end
        local function inner()
            t.k = function() c = p end
        end
        f(q)
    end
    local z
    keep(function() z = z end)
end
--@ a list item computed in a register used again
return function(p, q)
    t = {}
    t = { two(t[1] or 0), 1 }
    local k, v = f(p)
    while q do
        v = f()
    end
    return #t, two(p.k or q)
end
--@ a result nothing reads, of a variable the functions made in a loop share
return function(p, q)
    local x, y = two(q)
    while y do
        x = 1
        f(y)
        keep(function() x = step(x) return x end)
    end
    local z = f(q)
    while p do
        z = 1
        f(p)
        keep(function() z = step(z) return z end)
    end
end
--@ a value chosen in a repeat loop goes into a table under its own name
return function(p, q)
    repeat
        local x = if q then f(1) else p
        x = { k = f(x) }
        f(x)
    until x
end
--@ a second name for a function, and a value put back where it is
return function(p)
    p(two(f() or 0) - 1)
    for e in p do
        local function b() end
        b = b
        p(b)
        b = b or e
        b = b
        f(b)
    end
end
--@ parentheses that cut a call to one value, in lists within lists
return function(p, q)
    f({ { (two(p)) } })
    f({ { { (p:k(q)) } } })
    f({ { two(p) } }, { { (two(q)), 1 } })
    return { { (f(p)) } }
end
--@ a loop over one value of a call
return function(p, q)
    for k, v in (two(p)) do
        f(k, v)
    end
    for k in (p.k:each(q)) do
        f(k)
    end
    for k, v in q, (two(p)) do
        f(k, v)
    end
    for k, v in two(p) do
        f(k, v)
    end
end
--@ a list of one item under a number
return function(p, q)
    t = { [1] = f(p) }
    local a = {}
    a[1] = f(q)
    t.k = a
    f({ [2] = p }, { [1] = p, [2] = q })
end
--@ two chosen values that take turns in one register
return function(p)
    local v
    t = two(1, f() or 0)
    local g
    f(v or 0)
    p = { t, (p[p] or 0) * 2 }
    f(1 - (t or 0))
end
--@ blocks one after the other whose locals share a name, one of them shared with a function
return function(p, q)
    do
        local a
        a = f(1)
        keep(function() a = step(a) return a end)
    end
    do
        local a, b = if q then f(2) else 1, 3
        f(b, a)
    end
    do
        local a
        if p then
            a = f(3)
            f()
        else
            a = f(4)
        end
        f(a)
    end
end
--@ parts of an expression where a dead local without a value was
return function(p, q)
    do
        local a, b = { 1 }
        f(b, a)
    end
    f(f(1).k)
    f({ q, f(1) })
    t.k = { k = { q, f(2) } }
    if p then
        return { k = { k = f() } }
    end
end
--@ a list that reads a variable no function shares yet, with another whose value is chosen
return function(p)
    local a
    if p then
        return #{ a, p or t.n }
    end
    keep(function() a = 1000 end)
    return { a, p or t.n, a }
end
--@ a function in a list, and the same code again where it was not called
return function(p)
    t.a = { function() return t:m() end, 1 }
    f(#(t:m()))
    if t:m(f()) or 1 then
        f()
    end
end
--@ a table filled just ahead of a loop over a chosen value
return function(p)
    t.a = { k = #f() }
    for k in if p then (t:m()) else next do
        f(k)
    end
end
--@ a register a loop's counter shared with a function before it held a chosen value
return function(p)
    v = { p, (v.x or 0) * 2 }
    local g
    for i = 1, v do
        g = function() return i end
    end
    local a = 1 - (f or 0)
end
--@ a method called for a list only a test reads, where a dead local without a value was
return function(p, q)
    do
        local a, b = p
        f(b, a)
    end
    if { t:m((f(q))) } then
        f()
    end
end
--@ a loop's test reads a local made after a block that never comes back
return function(p)
    repeat
        if t then
        end
        if p then
            if more() then
                return 1
            end
            return 2
        end
        local a = f()
        if a == 1 then
            f()
        end
    until a
end
--@ loops whose header ends in a call's values
return function(p, ...)
    for k, v in next, f(p) do
        f(k)
    end
    for k in p.x, ... do
        f(k)
    end
    for k in f(1), (f(2)) do
        f(k)
    end
    local a, b = f(p)
    for k in next, a, b do
        f(k)
    end
    for k in next, b, a do
        f(k)
    end
end
--@ the value of a call that gives none
return function(p, q)
    local acc = p
    local function add()
        local function set()
            acc = q
        end
        acc = acc + set()
    end
    add()
    local function gen()
        step()
    end
    local a = gen()
    a, r = two(p)
    local b, c = gen()
    c, r = two(b)
    f(a, c)
end
--@ a call is given more than its function takes
return function(p, q)
    local acc = p
    local function add()
        local function set()
            acc = q
            return q
        end
        acc = acc + set(f(p))
    end
    add()
    f(acc)
end
--@ a variable set to itself after its value was made
return function(p)
    local a = 1
    a = f(9) * 2
    a = a
    local b = p
    b = b + 1
    b = b
    if p then
        b = b
    end
    return 4
end
--@ two variables of one name, each declared ahead of the functions that share it
return function(q)
    local g
    keep(function()
        return g()
    end)
    function g()
        f(1)
    end
    local g
    keep(function()
        return g()
    end)
    function g()
        f(2)
    end
    for i = 1, 3 do
        local g
        keep(function()
            return g()
        end)
        function g()
            f(i)
        end
    end
    local g = q
    keep(function()
        g += 1
    end)
    g = 5
    return g
end
--@ a value read ahead of the call it is compared with
return function(d, p)
    local function set()
        d = p
        g = 5
        return step()
    end
    repeat
        local before = d
    until before == set()
    repeat
        local a, before = 4, g
    until set() == before
    local before = g
    if set() == before then
        f(1)
    end
    local field = p.x
    if set() ~= field then
        f(2)
    end
    local limit = g
    f(set() == limit, set() < limit)
    f(g == set(), set() == g)
end
--@ a function called where the compiler writes out what it does
return function(p)
    local function walk(k)
        if k <= 0 then
            return
        end
        walk(-1)
    end
    wrap(function()
        walk(1)
    end)
    local function two(a, b)
        while more() do
            p = a
            break
        end
        return b
    end
    f(two(f(1)))
    walk(1)
    return p
end
--@ a register holds one local after another and the first is read again
return function(p, q)
    local x = f(q)
    local y = nil
    repeat
        y, x = x, y
        break
    until y == 1
    if y then
        return y and 1 or 2
    end
    return x, y
end
--@ an entry of a list is worked out by a function called in place
return function(state, p)
    local list = { g(1), (function()
        local on = f(state)
        return icon("heart", on)
    end)(), 5 }
    f(#{ nil, p and f(-31) or 0 })
    return list, { a = 1, b = (function()
        local on, off = f(state), f(p)
        return icon(on, off)
    end)(), c = g(5) }
end
--@ a helper's choice goes into fields, arguments, a comparison and a variable set again
local function num(x)
    return if h(x) == "number" then x else 0
end
return function(p, q)
    p.x = num(q.y)
    f(num(p.z), num(q))
    if num(p.y) > num(q) then
        f(q)
    end
    local s = f(p)
    s = num(s)
    return { s = s }
end
--@ a helper puts in what a call leaves out
local function part(parent, size, solid)
    local made = f("Part")
    made.solid = if solid == nil then true else solid
    made.size = size
    made.parent = parent
    return made
end
return function(p, q)
    local a = part(p, 4)
    part(a, 5, true)
    part(a, 6, false)
    part(a, 7, q)
    return a
end
--@ keys in brackets, numbers as keys and a default chosen by a call
return function(p, q)
    local t = { ["a"] = f(p), ["b"] = g(q) or (if h(p) then 1 else 2) }
    local u = { [1] = p, [2] = f(q), [3] = t }
    return t, u, { [p] = f(1), [q] = function() return t end, c = u }
end
--@ a local of each turn in a register an exchange used, written again for a closure
return function(p, q)
    q, p = p, q
    repeat
        local x1 = 1
        if more() then
        else
            x1 = q
            keep(function() x1 = step(x1) return x1 end)
        end
    until x1
    return p, q
end
--@ a loop that joins a text with itself
return function(p, q)
    local x1 = "a"
    while x1 do
        x1 = x1 .. x1
        if p then x1 = "b" .. x1 end
    end
    return x1
end
