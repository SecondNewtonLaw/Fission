--@ generic_for_registers
local function walk(list)
    local total = 0
    for _, value in list do
        total += value
    end
    local first, last = list[1], list[#list]
    for index, value in list do
        if value == first then
            total += index
        elseif value == last then
            total -= index
        end
    end
    for key in { a = 1 } do
        total = total .. key
    end
    return total, first, last
end

local function nested(rows)
    local out = {}
    for y, row in ipairs(rows) do
        local sum = y * 100
        for x, cell in ipairs(row) do
            sum += x * cell
        end
        local after = sum + #row
        table.insert(out, after)
    end
    return table.concat(out, " ")
end

print(walk({ 4, 5, 6 }))
print(nested({ { 1, 2 }, { 3 }, {} }))
--@ multret_widths
local function three()
    return 1, 2, 3
end

local function none() end

local function pass(...)
    return ...
end

local function count(...)
    return select("#", ...)
end

local function choose(flag, ...)
    if flag then
        return ...
    end
    return select(2, ...)
end

local function closed()
    local seen = {}
    for i = 1, 3 do
        local kept = i
        seen[i] = function()
            kept += 1
            return kept
        end
        if i == 3 then
            return 5, seen[i](), three()
        end
    end
end

local packed = { 0, three() }
print(count(), count(none()), count(three()), count(9, three()), #packed)
print(closed())
print(pass(pass(three())))
print((three()))
print(choose(true, 7, 8, 9))
print(choose(false, 7, 8, 9))
print(("%d-%d-%d"):format(three()))
print(count(pass(nil, nil)), count((pass(nil, nil))))
--@ nan_upvalue
local function make()
    local x = 0 / 0
    local function get()
        return x
    end
    if false then
        x = 1
    end
    return get
end

local got = make()()
print(got ~= got)
--@ shared_closure_captures
local base = 10
local function scale(value)
    return value * base
end

local function build(step)
    local held = step
    local function plain(value)
        return scale(value) + base
    end
    local function moving(value)
        held += step
        return plain(value) + held
    end
    return plain, moving
end

local plain, moving = build(1)
print(plain(2), moving(2), moving(2))
local _, other = build(5)
print(other(0), moving(0))
--@ template_constants
local function make()
    return { name = "n", size = 3, on = true, off = false }
end

local a, b = make(), make()
a.size = 9
print(a.name, a.size, a.on, a.off)
print(b.name, b.size, b.on, b.off)
--@ zero_sign_upvalue
local function reader(value)
    local x = value
    local function get()
        return 1 / x
    end
    if false then
        x = 1
    end
    return get
end

local up, down = reader(0), reader(-0)
print(up(), down())
print(up() > 0, down() < 0)
