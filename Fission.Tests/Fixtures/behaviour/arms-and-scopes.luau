--@ arm_local_read_after
local function read(xs, limit)
    local seen = {}
    for i = 1, #xs do
        local v = xs[i]
        local kind, size
        if type(v) ~= "string" then
            table.insert(seen, "skip")
            continue
        else
            kind = string.sub(v, 1, 1)
            size = #v
        end
        if size > limit then
            table.insert(seen, kind .. "!")
        else
            table.insert(seen, kind .. size)
        end
        size += limit
        table.insert(seen, size)
    end
    return table.concat(seen, ",")
end
print(read({ "alpha", 3, "be", false, "gamma ray" }, 4))
local function first(x, y)
    local a
    if x then
        a = y * 2
    else
        return "none"
    end
    local b = a + 1
    a = b * b
    return a, b
end
print(first(true, 4))
print(first(false, 4))
--@ capture_after_guard
local function pick(n, xs)
    local out = {}
    local i = 0
    while i < #xs do
        i += 1
        local v = xs[i]
        if v % n == 0 then
            continue
        end
        out[#out + 1] = function(k)
            return v + (k or 0)
        end
    end
    return out
end
for _, f in pick(2, { 3, 4, 5, 6, 7 }) do
    print(f(), f(10))
end
local function count(xs)
    local out = {}
    for i, v in xs do
        if v == nil or v < 0 then
            continue
        end
        local n = 0
        out[#out + 1] = function()
            n += v
            return n, i
        end
    end
    return out
end
for _, f in count({ 5, -1, 6 }) do
    print(f())
    print(f())
end
--@ exit_flag
local function scan(bytes, total)
    local i, open = 1, false
    local s = 3
    while s ~= 0 do
        if s == 1 then
            total -= bytes[i]
            i += 1
            s = 3
        elseif s == 2 then
            if bytes[i] == 99 then
                s = 5
            else
                total += bytes[i]
                i += 1
                s = 3
            end
        elseif s == 3 then
            if i <= #bytes then s = 2 else s = 6 end
        elseif s == 5 then
            i += 1
            if i <= #bytes then
                s = 1
            else
                open = true
                s = 6
            end
        elseif s == 6 then
            s = 0
        end
    end
    return total, open
end
print(scan({ 1, 2, 3 }, 10))
print(scan({ 1, 99, 3 }, 10))
print(scan({ 1, 2, 99 }, 10))
print(scan({}, 10))
--@ follow_ahead_of_test
local function walk(n)
    local sum, i = 0, 0
    while i < n do
        i += 1
        local j = 0
        while j < i do
            j += 1
            if (i + j) % 5 == 0 then
                sum += 100
                break
            end
            if j == 3 then
                continue
            end
            sum += j
        end
        sum += i
        repeat
            sum -= 1
        until sum % 3 == 0
    end
    return sum
end
for n = 0, 7 do
    print(walk(n))
end
local function find(rows, want)
    for y, row in rows do
        for x, v in row do
            if v == want then
                return x, y
            end
            if v < 0 then
                break
            end
        end
    end
    return "no"
end
print(find({ { 1, 2 }, { -1, 9 }, { 3, 9 } }, 9))
print(find({ { 1, 2 } }, 9))
--@ length_after_ipairs
local function fill(xs)
    local out = {}
    for _, v in ipairs(xs) do
        out[#out + 1] = v * 2
    end
    local n = #out
    out[n + 1] = "end"
    return n, #out, out[n + 1]
end
print(fill({ 1, 2, 3 }))
print(fill({}))
local function whole()
    local list = { 4, 5, 6 }
    local total = 0
    for i, v in ipairs(list) do
        total += i * v
        if v == 5 then
            list[#list + 1] = 1
        end
    end
    return total, #list
end
print(whole())
local empty = {}
if #empty > 0 then
    print("never")
end
empty[1] = 7
if #empty > 0 then
    print("once", empty[1])
end
--@ two_way_machine
local function weave(items, left, note)
    local at, sum = 0, 0
    local step = 10
    while step ~= -1 do
        if step == 10 then
            if left then step = 20 else step = 30 end
        elseif step == 20 then
            at += 1
            sum += items[at]
            note("left", sum)
            if at == #items then
                step = 40
            elseif sum > 6 then
                step = 30
            else
                step = 20
            end
        elseif step == 30 then
            at += 1
            sum -= items[at]
            note("right", sum)
            if at == #items then
                step = 40
            elseif sum < 2 then
                step = 20
            else
                step = 30
            end
        elseif step == 40 then
            step = -1
        end
    end
    return sum
end
print(weave({ 4, 3, 5, 1, 2 }, true, print))
print(weave({ 4, 3, 5, 1, 2 }, false, print))
print(weave({ 9 }, true, print))
local function watched(n)
    local step = 1
    local seen = {}
    while step ~= 0 do
        if step == 1 then
            step = 2
        elseif step == 2 then
            table.insert(seen, step)
            n -= 1
            step = n > 0 and 3 or 4
        elseif step == 3 then
            step = 2
        elseif step == 4 then
            step = 0
        end
    end
    return #seen, seen[1]
end
print(watched(3))
--@ zero_and_equal
local function same(x)
    if x == 3 then
        print(x, x + 1)
    else
        print(3, 4)
    end
    if x == 0 then
        print(1 / x)
    else
        print(1 / 0)
    end
    if x == 5 then
        print(x * 2)
    end
end
same(3)
same(0)
same(-0)
same(5)
--@ dropped_arm
local function f(a, b)
    if a then
        a, b = b, a
        b = (b * 3) % 97
        if -a < a then
            b = (b * 31 + 13) % 9973
            local t = { a - 2.5, 7 }
            a = (a * 31 + (a - b)) % 9973
        elseif b ~= a then
            local x = b - 100
        end
    end
    return a, b
end
print(f(3, 4))
print(f(-3, 4))
print(f(3, -4))
--@ loop_exit_through_jump
local function settle(a, b, n)
    local x = 0
    if a then
        repeat
            while n > 0 do
                n -= 1
            end
            x += 1
        until x >= 3 or (b >= #`{b}:{a}` or ((b < x and n < a)) == ((1 <= n) == (b < x)))
    elseif (a == b) == (x > (if b ~= 5 then b else n)) then
    end
    for step = 1, 2 do
        x += step
    end
    return x, (if (0 or a) % 3 == 0 then a else b), -x
end
print(settle(1, 2, 3))
print(settle(4, 0, 0))
print(settle(nil, 5, 0))
print(settle(2, 9, 1))
local function count(a, b, q, r, t)
    for p = 4, 1, -1 do
        if p ~= a then
            while q < 4 and (r > (a or 0) and p % 3 == 0) do
                q += 1
            end
        elseif (b or a) > (b or p) then
            if (t + b == 1) == (a >= a) then
            end
        end
        local function unused(i)
        end
    end
    return q
end
print(count(4, 1, 0, 9, 2))
print(count(3, false, 0, 9, 2))
print(count(1, 2, 0, 0, 2))
--@ unread_arith
local function f(a, b)
  if a then
    local t = { b - 2.5 + 0, a }
    a = a * 31
  end
 return a
end
print(f(2, 3))
local function g(a, b)
  if a then
    local t = b - 2.5 + 0
    a = a * 31
  end
 return a
end
print(g(2, setmetatable({}, {__sub = function(x, y) print("sub", y) return 1 end})))
local ok, e = pcall(f, 2, "x")
print(ok)
--@ until_andor
local function f(a, b, n)
    local t = 0
    local set = { [1] = true, [3] = true }
    repeat
        t += 1
        local p = a - t
    until t >= 4 or (b + (13 - b)) ~= (set[a] ~= nil and (n + p) or -b)
    return t
end
for a = 0, 4 do print(f(a, -13, 2), f(a, 2, 14), f(a, -2, 9)) end
--@ until_bools
local function f(a, b, n)
    local t = 0
    repeat
        t += 1
        local p = a - t
    until t >= 3 or ((a + a) < (b or p) and (not (t <= n) or (a == 255) == ((64 ~= p or a < -1))))
    return t
end
for a = -3, 4 do print(f(a, nil, 2), f(a, 2, 1), f(a, false, 9)) end
--@ until_captured_call
local log = {}
local function run(a, b, t)
    local bump
    local n = 0
    for i = 0, 6, 2 do
        repeat
            n += 1
            table.insert(log, a)
        until n >= 12 or (b // 4) < (math.floor(a) - (t + b))
        bump = function()
            a = a * 3
            return a
        end
        b += 4
    end
    return n, bump(), a
end
print(run(1.5, 8, 0))
print(run(40, 8, 1))
local meta = setmetatable({}, { __idiv = function(x, y) table.insert(log, "div") return y end, __add = function(x, y) table.insert(log, "add") return 8 end })
print(pcall(run, 40, meta, 1))
print(#log, log[#log])
--@ until_eqbools
local function f(a, b, n)
    local t = 0
    repeat
        t += 1
        local p = a - t
    until t >= 5 or ((b < t) == (n ~= t) and ((p + n) < (p - b) or p < 31))
    return t
end
for a = 30, 40, 2 do print(f(a, 1, 2), f(a, 2, 1), f(a, -2, 9)) end
--@ until_orval
local function f(a, b, n)
    local t = 0
    repeat
        t += 1
        local p = t * 2
    until t >= 3 or p > ((b or 255) + math.floor(a) + math.ceil(t))
    return t
end
for a = -3, 4 do print(f(a, nil), f(a, 2)) end
--@ until_value
local function f(a, b, n)
    local t = 0
    repeat
        t += 1
        local p = t * 2
    until t >= 5 or p > (if (n < 0) == (a % 3 == 1) then n else #tostring(t + n))
    return t
end
for a = 0, 4 do for n = -2, 3 do print(f(a, 1, n)) end end
--@ while_ifval
local function f(a, b, n)
    local q = 0
    while q < 5 and -b > math.min((if q <= a then -1 else b), a // 4) do
        q += 1
        if n and q == n then b -= 1 end
    end
    return q, b
end
for a = -9, 9, 3 do print(f(a, -3), f(a, 2, 1), f(a, -2, 2)) end
