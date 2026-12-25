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
--@ a value worked out right before leaving the loop is read after it
local function balanced(next)
    local bad = false
    while true do
        local c, d = next()
        if c == "end" then
            bad = bad or d ~= 0
            break
        end
        if d < 0 then bad = true end
    end
    return not bad
end
local function from(list)
    local i = 0
    return function()
        i += 1
        return table.unpack(list[i])
    end
end
print(balanced(from({ { "a", 1 }, { "end", 1 } })))
print(balanced(from({ { "a", -1 }, { "end", 0 } })))
print(balanced(from({ { "a", 1 }, { "end", 0 } })))
--@ two ways out of a loop set the values read after it
local function first(next, x)
    local r, seen = 0, 1
    for i = 1, 5 do
        local c = next()
        if c == "end" then
            r = x and i or 7
            break
        elseif c == "stop" then
            seen = r == 0 and c or "late"
            break
        end
        seen += 1
    end
    return r + 1, seen
end
local function from(list)
    local i = 0
    return function()
        i += 1
        return list[i]
    end
end
print(first(from({ "a", "end" }), true))
print(first(from({ "a", "end" }), false))
print(first(from({ "stop" }), 1))
print(first(from({}), 1))
--@ a counted loop that runs out goes on elsewhere than one it breaks out of
local function run(cut)
    local state, list, turns = "run", {}, 0
    while state ~= "stop" do
        if state == "run" then
            for j = 1, 4 do
                if j == cut then
                    state = "pause"
                    break
                end
                list[#list + 1] = j
            end
            if state == "run" then state = "stop" end
        elseif state == "pause" then
            turns += 1
            list[#list + 1] = "p"
            state = turns < 3 and "run" or "stop"
        end
    end
    return table.concat(list, "|")
end
print(run(3))
print(run(9))
--@ a loop over a list that runs out goes on elsewhere than one it breaks out of
local function find(rows, key)
    local tries, state = 0, 1
    while true do
        if state == 1 then
            state = 3
            for _, row in ipairs(rows) do
                if row == key then
                    state = 2
                    break
                end
            end
        elseif state == 2 then
            tries += 1
            key = rows[tries]
            state = tries > 2 and 3 or 1
        else
            break
        end
    end
    return tries, key
end
print(find({ 1, 2, 3 }, 2))
print(find({ 1, 2, 3 }, 9))
print(find({}, 1))
--@ the last pass of an unrolled loop sets a value read after the loop around it
local function push(stack, v)
    v = v + #stack
    return v
end
local function walk(n)
    local stack = {}
    local last = 0
    for i = 1, n do
        for j = 1, 2 do
            last = push(stack, i + j)
            if last % 4 == 0 then break end
        end
        stack[#stack + 1] = i
    end
    return last, #stack
end
print(walk(6))
print(walk(0))
--@ sums of two inlined loops are both read by one call
@native
local function squares(n)
    local s = 0
    for i = 1, n do
        s = s + i * i
    end
    return s
end
@native
local function steps(n)
    local t = 0
    local i = 0
    while i < n do
        i = i + 1
        t = t + i
    end
    return t
end
local inputs = { 3, 10 }
for i = 1, #inputs do
    print("sums", squares(inputs[i]), steps(inputs[i]))
end
--@ three results of one inlined function are read together
local function shift(p, d)
    p = p + d
    if p < 0 then print("neg") end
    return p
end
local pos = { x = 8, y = 1 }
local function step(dx)
    pos.x = shift(pos.x, dx)
    local a = shift(pos.y, pos.x)
    return a
end
print(step(1), step(3), step(-9))
--@ two inlined loops count under one name and are joined later
local function run(s)
    local n = 0
    local i = 1
    while i <= #s do
        if string.sub(s, i, i) ~= "a" then break end
        n = n + 1
        i = i + 1
    end
    return n, i
end
print(run("aaaaa") .. "|" .. run("ab"))
print(run("ab") .. run("aab") .. run("b"))
--@ a list built by an inlined loop is walked by the next one
local function cons(h, t)
    return function(i)
        if i == 1 then return h end
        return t and t(i - 1) or nil
    end
end
local function build(n)
    local list = nil
    for i = 1, n do
        list = cons(i * 2, list)
    end
    return list
end
local function sum(n, want)
    local l = build(n)
    local hits = 0
    for i = 1, want do
        local v = l(i)
        if v == nil then break end
        hits = hits + v
    end
    return hits
end
print(sum(4, 2))
print(sum(3, 9))
--@ a flag set at the end of each pass is tested by the next
local log = {}
local function note(v)
    log[#log + 1] = tostring(v)
    return v
end
local function run(n)
    local seen = false
    local out = {}
    local i = 0
    while true do
        i = i + 1
        if i > n then break end
        if seen and note(i) then out[#out + 1] = "s" .. i else out[#out + 1] = "f" .. i end
        if note(i) and false then out[#out + 1] = "never" end
        if note(seen) or true then out[#out + 1] = "o" end
        seen = true
    end
    return table.concat(out, " ")
end
print(run(3))
print(table.concat(log, ","))
--@ one assignment stores into a place its own names chose, then changes them
local function pick(step)
    return step * 10, step % 3 + 1, step % 2 + 1
end
local function fill(rows, step)
    local row, column = 1, 2
    local seen = {}
    rows[row][column], row, column = pick(step)
    seen[row or 0], seen.last = column, row
    return rows[1][2], row, column, seen[row], seen.last
end
for step = 1, 4 do
    print(fill({ { 0, 0 }, { 0, 0 } }, step))
end
local function shift(rows, step)
    local at = 2
    rows[at], at = pick(step)
    return rows[2], at
end
print(shift({}, 4), shift({}, 5))
--@ a loop trades a variable with a field through the register it leaves dead
local box = { n = 0 }
local first, second = 0, 0
for i = 1, 3 do
    first, second = box.n + i, first
    box.n, second = second, box.n
end
print(box.n, first, second)
local function turn(limit)
    local state = { n = 1 }
    local older, newest = 5, 7
    local i = 0
    while i < limit do
        i += 1
        older, newest = newest, state.n + i
        state.n, older = older, state.n
        if i == 2 then
            older, newest = newest, older
        end
    end
    return state.n, older, newest
end
print(turn(0), turn(1))
print(turn(2), turn(4))
--@ a test reads what the arm behind it overwrites
local function cleared(v, w)
    local out = {}
    if v then
        v = false
        if w > 3 then
            v = 7
            out[#out + 1] = tostring(v)
        end
    else
        v = 7
        out[#out + 1] = tostring(v)
    end
    out[#out + 1] = tostring(v)
    return table.concat(out, ",")
end
local function raised(v, w)
    local out = {}
    if v then
        v = true
        if not (w > 3) then
            v = 7
            out[#out + 1] = tostring(v)
        end
    else
        v = 7
        out[#out + 1] = tostring(v)
    end
    out[#out + 1] = tostring(v)
    return table.concat(out, ",")
end
for _, v in { true, false, 0 } do
    print(cleared(v, 1), cleared(v, 5), raised(v, 1), raised(v, 5))
end
print(cleared(nil, 1), raised(nil, 5))
