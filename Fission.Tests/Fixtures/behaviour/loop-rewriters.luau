--@ boolean_equality
local on, off = true, false
for step = 1, 2 do
    if on == off then
        print("equal", step)
    else
        print("different", step)
    end
    if on ~= off then
        off = not off
    end
end
print(on, off, on == off)

local same = 0
local flag = true
while flag == true do
    same += 1
    flag = false
    if flag == false then
        same += 10
    end
end
print(same, flag)
--@ break_arm_scope
local function scan(items, wanted)
    local index = 0
    local seen = "none"
    while true do
        index += 1
        local item = items[index]
        if item == nil or item == wanted then
            print("stopped at", index, item)
            break
        end
        seen = item
    end
    return index, seen
end
print(scan({"a", "b", "c"}, "c"))
print(scan({"a", "b"}, "z"))
print(scan({}, "z"))

local item = "outer"
local at = 0
while true do
    at += 1
    local item = at * 2
    if item > 5 then
        print("inner", item)
        break
    end
end
print(item, at)
--@ continue_reaches_until
local tries = 0
repeat
    tries += 1
    if tries < 5 then
        continue
    end
    print("fifth")
until tries >= 3
print(tries)

local left = 4
repeat
    left -= 1
    if left % 2 == 0 then
        continue
    end
    print("odd", left)
until left <= 0
print(left)
--@ counter_in_until
local function rounds(size, limit)
    local outer = 0
    repeat
        outer += 1
        local i = 0
        while true do
            i += 1
            if i >= size then
                break
            end
        end
    until i + outer >= limit
    return outer
end
print(rounds(3, 7))
print(rounds(1, 1))

local function shadowed(values)
    local bound = math.max(1, #values)
    local i = 0
    local sum = 0
    while true do
        i += 1
        sum += values[i] or 0
        if i >= bound then
            break
        end
    end
    local names = {}
    for bound = 7, 8 do
        names[#names + 1] = bound .. ":" .. i
    end
    return sum, table.concat(names, " ")
end
print(shadowed({1, 2, 3}))
print(shadowed({}))
--@ guard_chain_outer_break
local function check(values)
    local passes = 0
    while true do
        passes += 1
        if values[1] == passes then
            print("one", passes)
            break
        end
        if values[2] == passes then
            print("two", passes)
            break
        end
        if values[3] == passes then
            print("three", passes)
            break
        end
        if values[4] == passes then
            print("four", passes)
            break
        end
        print("none", passes)
        if passes > 5 then
            break
        end
    end
    return passes
end
print(check({3, 2, 7, 9}))
print(check({9, 9, 9, 4}))
print(check({9, 9, 9, 9}))

for round = 1, 3 do
    if round == 1 then
        print("skip", round)
        continue
    end
    if round == 2 then
        print("skip", round)
        continue
    end
    if round == 3 then
        print("stop", round)
        break
    end
    print("unreached")
end
--@ jump_liveness
local function last(values)
    local found = "nothing"
    for index = 1, #values do
        local mark = 0
        for _ = 1, 3 do
            mark += 1
        end
        if values[index] < 0 then
            found = mark + index
            break
        end
        if values[index] == 0 then
            found = "zero"
            continue
        end
        found = "positive"
    end
    return found
end
print(last({1, 2, -1, 4}))
print(last({1, 0}))
print(last({0, 3}))
print(last({}))

local total, state = 0, 0
for index = 1, 4 do
    if index == 3 then
        for _ = 1, 2 do
            state += 5
        end
        break
    end
    state = index
end
total += state
print(total, state)
--@ loop_variable_copies
for i = 1, 3 do
    local x, y = i, 0
    x += 10
    y += x
    print(i, x, y)
end

for i = 1, 2 do
    local x = i
    x *= 3
    print(x, i)
end

for i = 1, 2 do
    local x = i
    local read = function()
        return x, i
    end
    x += 5
    print(read())
end

for i = 1, 4 do
    local rest = i
    while rest > 1 do
        rest -= 2
    end
    print(rest)
end
--@ other_arm_effects
local function walk(node)
    local depth, path = 0, ""
    while true do
        depth += 1
        if node.next then
            path ..= node.name
            node = node.next
        else
            return depth, path .. node.name
        end
    end
end
print(walk({name = "a", next = {name = "b", next = {name = "c"}}}))
print(walk({name = "x"}))

local function shrink(size)
    local steps = {}
    while true do
        if size <= 1 then
            return #steps, table.concat(steps, ",")
        else
            steps[#steps + 1] = size
            size = size // 2
        end
    end
end
print(shrink(20))
print(shrink(1))
--@ repeat_arm_shadow
local function parse(tokens)
    local at = 0
    local value = "start"
    repeat
        at += 1
        local token = tokens[at]
        if token == "x" then
            local value = "inner"
            print(value, at)
        else
            print("plain", token)
        end
        value = value .. (token or "?")
    until token == nil or at >= 4
    return value
end
print(parse({"a", "x", "b"}))
print(parse({"x", "x", "x", "x", "x"}))

local function wait(step)
    local passes = 0
    repeat
        local done, code = step(passes)
        passes += 1
        if code == 2 then
            print("two")
        end
    until done
    return passes
end
print(wait(function(pass)
    return pass >= 3, pass
end))
--@ replayed_table
local function run(times)
    local out
    local reader = function()
        return out
    end
    for pass = 1, 3 do
        out = {1, 2}
        out[pass] = pass * 10
    end
    local got = reader()
    return times, got[1], got[2], got[3]
end
print(run(3))

local last
for pass = 1, 2 do
    last = {mode = "idle", count = 0}
    last.count = pass
end
print(last.mode, last.count)
--@ rotated_declarations
local function counter(limit)
    local at = 0
    return function()
        at += 1
        return at < limit, at * 10
    end
end

local function drain(step)
    local sum = 0
    while true do
        local more, value = step()
        if not more then
            return sum, value
        end
        sum += value
    end
end
print(drain(counter(4)))
print(drain(counter(1)))

local function collect(step)
    local readers = {}
    while true do
        local more, value = step()
        if not more then
            break
        end
        readers[#readers + 1] = function()
            return value
        end
    end
    return readers
end
for index, read in ipairs(collect(counter(4))) do
    print(index, read())
end

local function apply(step)
    while true do
        local function double(value)
            return value * 2
        end
        local more, value = step()
        if not more then
            return double(value)
        end
        print("doubled", double(value))
    end
end
print(apply(counter(3)))
--@ state_machine
local function machine(start)
    local state, out = start, {}
    while true do
        if state == 1 then
            out[#out + 1] = "one"
            state = 3
        elseif state == 2 then
            out[#out + 1] = "two"
            state = 4
        elseif state == 3 then
            out[#out + 1] = "three"
            state = 2
        else
            break
        end
    end
    return table.concat(out, " "), state
end
print(machine(1))
print(machine(2))

local state, trail = 1, ""
while state ~= 0 do
    if state == 1 then
        trail ..= "a"
        state = 2
    elseif state == 2 then
        trail ..= "b"
        state = 3
    elseif state == 3 then
        trail ..= "c"
        state = 0
    end
end
print(trail, state)
--@ store_through_container
local cell = {0, 0, 0}
local box = {cell = cell}
for i = 1, 3 do
    cell[i] = i * i
end
print(box.cell[1], box.cell[2], box.cell[3])

local row = {}
local rows = {row}
for i = 1, 2 do
    row[i] = 10 * i
end
row = nil
print(rows[1][1], rows[1][2])

local function fill()
    local kept = {count = 0}
    local function count()
        return kept.count
    end
    for _ = 1, 4 do
        kept.count += 1
    end
    return count
end
print(fill()())
--@ stride_residue
local function hits(first, last, shift, modulus)
    local seen = {}
    for i = first, last do
        if (i + 1) % 4 == shift % 4 then
            seen[#seen + 1] = i
        end
    end
    return table.concat(seen, " "), modulus
end
print(hits(1, 14, 3, 4))
print(hits(-5, 6, 2, 4))

local big = {}
for i = 1, 30 do
    if i % 7 == 3 then
        big[#big + 1] = i
    end
end
print(table.concat(big, " "))

local down = {}
for i = 20, 1, -1 do
    if (i - 2) % 6 == 1 then
        down[#down + 1] = i
    end
end
print(table.concat(down, " "))

for i = 5, 40 do
    if i % 1000003 == 9 then
        print("only", i)
    end
end
--@ table_changed_in_loop
local queue = {"a", "b"}
local alias = queue
local taken = 0
while #queue > 0 do
    table.remove(alias)
    taken += 1
end
print(taken, #queue)

local list = {1, 2, 3}
for step = 1, 3 do
    if #list == 3 then
        print("three", step)
    end
    table.insert(list, step)
end
print(#list, list[4], list[6])

local flags = {ready = false}
local same = flags
for step = 1, 2 do
    if flags.ready then
        print("ready", step)
    else
        print("waiting", step)
    end
    same.ready = true
end
--@ table_lengths
local mixed = {[1] = "a", "b"}
print(mixed[1])

local numbers = {5, 6, 7}
local total = 0
for index = 1, #numbers do
    total += numbers[index]
end
print(total)

local sparse = {1, nil, 3}
local present = 0
for index = 1, 3 do
    if sparse[index] ~= nil then
        present += 1
    end
end
print(present)

local grown = {}
grown[1] = "x"
grown[2] = "y"
grown[2] = nil
print(#grown, grown[1], grown[2])
--@ tandem_loops
local function pairsOf(count)
    local sums, products = {}, {}
    local i = 1
    while i <= count do
        sums[i] = i + i
        i += 1
    end
    local j = 1
    while j <= count do
        products[j] = j * j
        if j == 3 then
            count = 4
        end
        j += 1
    end
    return #sums, #products, i, j, count
end
print(pairsOf(2))
print(pairsOf(6))

local log = {}
for i = 1, 3 do
    log[#log + 1] = "first" .. i
end
for i = 1, 3 do
    log[#log + 1] = "second" .. i
end
print(table.concat(log, " "))
