--@ break_after_inner_while
local function run(limit)
    local log = {}
    for i = 1, 4 do
        local k = 0
        while k < i do
            k += 1
            if k == limit then
                break
            end
        end
        table.insert(log, i .. ":" .. k)
        if k == limit then
            break
        end
        table.insert(log, "-")
    end
    table.insert(log, "end")
    return table.concat(log, " ")
end

print(run(2))
print(run(9))
--@ code_before_break
local function scan(text)
    local depth, note = 0, "balanced"
    for i = 1, #text do
        local c = text:sub(i, i)
        if c == "(" then
            depth += 1
        elseif c == ")" then
            depth -= 1
            if depth < 0 then
                note = "closed at " .. i
                break
            end
        elseif c == "!" then
            note = "stopped"
            break
        end
    end
    print(note, depth)
end

scan("(a)(b)")
scan("(a))(")
scan("((x!)")

local n = 0
while n < 100 do
    n += 7
    if n % 5 == 0 then
        n = -n
        print("negated")
        break
    end
end
print(n)
--@ continue_into_compound_until
local function run(stop, last)
    local n, log = 0, {}
    repeat
        n += 1
        if n % 3 == 0 then
            continue
        end
        table.insert(log, n)
    until n == stop or n >= last
    return table.concat(log, " ") .. " | " .. n
end

print(run(6, 100))
print(run(-1, 7))

local function both(a, b)
    local n = 0
    repeat
        n += 1
        if n == 2 then
            continue
        end
        a -= 1
    until n > 1 and (a < 0 or b < n)
    return n
end

print(both(1, 9), both(9, 1), both(4, 5))
--@ for_always_leaves
local function first(items)
    local found = "nothing"
    for index, item in items do
        if item > 10 then
            found = "big " .. index
        else
            found = "small " .. index
        end
        break
    end
    return found
end

local function upTo(n)
    for i = 1, n do
        while i < 5 do
            i += 2
            if i == 4 then
                return "four"
            end
        end
        print("left at", i)
        break
    end
    return "done"
end

print(first({}))
print(first({ 3, 30 }))
print(first({ 30, 3 }))
print(upTo(0))
print(upTo(3))
for i = 2, 2 do
    while i < 5 do
        i += 2
        if i == 4 then
            print("two")
            break
        end
    end
    break
end
--@ for_body_opens_with_while
local seen = {}
for i = 1, 3 do
    while #seen < i * 2 do
        table.insert(seen, i)
    end
    table.insert(seen, 0)
end
print(table.concat(seen, ","))

for _, word in { "ab", "cde" } do
    while #word < 5 do
        word = word .. "."
    end
    print(word)
end
--@ loops_with_one_header
local function walk(n)
    local log = {}
    while true do
        repeat
            n -= 1
            if n % 5 == 0 then
                table.insert(log, "break" .. n)
                break
            end
            table.insert(log, n)
        until n % 4 == 0
        if n < 0 then
            break
        end
        table.insert(log, "outer")
    end
    return table.concat(log, " ")
end

print(walk(11))

local function steps(a, b)
    local rounds = 0
    repeat
        repeat
            a -= 1
            rounds += 1
        until a % 3 == 0
        b -= 1
    until b <= 0
    return a, rounds
end

print(steps(10, 2))
print(steps(1, 3))

local function drain(queue)
    local sum = 0
    while true do
        while #queue > 0 do
            sum += table.remove(queue)
        end
        if sum > 20 then
            return sum
        end
        table.insert(queue, sum + 1)
    end
end

print(drain({ 1, 2, 3 }))
--@ repeat_left_by_return
local function find(list, wanted)
    local at = 0
    repeat
        at += 1
        local value = list[at]
        if value == nil then
            return "missing after " .. at
        end
        if value == wanted then
            return "at " .. at
        end
    until false
end

local function mixed(limit)
    local n = 1
    repeat
        if n == 7 then
            return "seven"
        end
        n *= 2
        if n == 16 then
            n = 7
        end
    until n > limit
    return "over " .. n
end

print(find({ "a", "b", "c" }, "b"))
print(find({ "a", "b", "c" }, "z"))
print(mixed(5))
print(mixed(100))
--@ return_heads_endless_loop
local function f(early)
    local n = 0
    while true do
        if early then
            return "early"
        end
        n += 1
        if n > 3 then
            break
        end
    end
    print("counted", n)
    return "late"
end

print(f(true))
print(f(false))
--@ while_test_value_used_in_body
local queue = { "x", "yy", "zzz" }
local function pop()
    return table.remove(queue, 1)
end

while true do
    local item = pop()
    if not item then
        break
    end
    print(item, #item)
end

local left = 3
local function tick()
    left -= 1
    return left
end

while tick() > 0 do
    print("tick", left)
end

local reads = {}
while true do
    local current = tick()
    table.insert(reads, function()
        return current
    end)
    if current < -4 then
        break
    end
end
for _, read in reads do
    print(read())
end
