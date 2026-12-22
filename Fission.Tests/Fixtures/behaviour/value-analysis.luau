--@ cube_of_constant
local base = 1.3
print(string.format("%.17g", base ^ 3))
--@ field_changed_through_and_or
local a, b = {}, {}
a.run = bit32.bxor
b.run = bit32.bxor
local pick = tonumber("1") == 1
local chosen = pick and a or b
chosen.run = bit32.bor
print(a.run(170, 204), b.run(170, 204))
--@ field_changed_through_cell
local operations = {}
operations.run = bit32.bxor
local current = operations
local function change()
    current.run = bit32.band
    current = nil
end
change()
print(operations.run(170, 204), current)
--@ field_changed_through_choice
local function change(first, second, useSecond)
    local chosen = first
    if useSecond then
        chosen = second
    end
    chosen.run = bit32.band
end
local a, b = {}, {}
a.run = bit32.bxor
b.run = bit32.bxor
change(a, b, #tostring(1) == 1)
print(a.run(170, 204), b.run(170, 204))
--@ flag_flipped_by_closure
local function run(start)
    local flag = start
    local function flip()
        flag = not flag
    end
    local value = "unset"
    if flag then
        value = "first"
    end
    flip()
    if flag then
        return value
    end
    return "flipped " .. value
end
print(run(true), run(false))
--@ inner_table_filled_late
local inner = {}
local outer = {}
outer.inner = inner
local function read(holder)
    local run = holder.inner.run
    return if run then run(170, 204) else "none"
end
print(read(outer))
inner.run = bit32.bxor
print(read(outer))
--@ library_behind_or
local function run(flag)
    local library = bit32 or {}
    local chosen = flag and library.band or library.bxor
    return chosen(170, 204)
end
print(run(true), run(false))
--@ library_replaced_elsewhere
local original, attach = bit32, setmetatable
local function replace()
    bit32 = { bxor = function(a, b)
        return a + b
    end }
    setmetatable = function()
        return { run = original.band }
    end
end
replace()
local bxor = bit32.bxor
print(bxor(170, 204), bit32.bxor(1, 1))
local operations = {}
operations.run = original.bxor
print(setmetatable(operations, {}).run(170, 204))
bit32, setmetatable = original, attach
print(bit32.bxor(1, 1))
--@ looked_up_type_after_branch
local world = {}
function world:FindFirstChildOfClass(name)
    return { class = name }
end
local held = "text"
if #tostring(12) == 2 then
    held = world:FindFirstChildOfClass("Folder")
end
local copy = held
print(type(copy), type(held))
for index = 1, 2 do
    local before = held
    print(index, type(before))
    held = index
end
--@ lookup_name_meets_other_names
local world = {}
function world:FindFirstChild(name)
    return { Name = name }
end
local function describe(door, key)
    local first = world:FindFirstChild("Door")
    local second = world:FindFirstChild("Key")
    return door .. "/" .. key .. ":" .. first.Name .. "/" .. second.Name
end
print(describe("a", "b"))
for lamp = 1, 2 do
    local third = world:FindFirstChild("Lamp")
    print(lamp, third.Name)
end
local function chest()
    return "function"
end
local fourth = world:FindFirstChild("Chest")
print(chest(), fourth.Name)
local outer = world:FindFirstChild("Box")
local function show(...)
    local box, rest = ...
    return box, rest, outer.Name
end
print(show(1, 2))
--@ lookup_of_reserved_words
local world = {}
function world:FindFirstChild(name)
    return name
end
function world:FindFirstChildOfClass(name)
    return name
end
local first = world:FindFirstChild("End")
local second = world:FindFirstChild("Repeat")
local third = world:FindFirstChildOfClass("Player Data")
local fourth = world:FindFirstChildOfClass("typeof")
print(first, second, third, fourth)
print(fourth, third, second, first)
--@ multret_builtin
local function pair()
    return 1, bit32.bor(4, 1)
end
local function count(...)
    return select("#", ...), ...
end
local function only()
    return bit32.bnot(0)
end
print(bit32.band(7, 3))
print(pair())
print(only())
print(count(9, bit32.bxor(170, 204)))
print(#{ 5, bit32.band(7, 3) })
print(bit32.bxor(1, bit32.band(7, 3)))
local list = { 8, bit32.lshift(1, 4) }
print(list[1], list[2])
--@ recursion_reads_callers_table
local function walk(previous, depth)
    local state = {}
    local early = if previous.run then previous.run(170, 204) else "none"
    if depth > 0 then
        print(depth, early, walk(state, depth - 1))
    end
    state.run = bit32.bxor
    return state.run(170, 204)
end
print(walk({}, 2))
--@ setmetatable_on_constant
local reached = false
local ok = pcall(function()
    local plain = 5
    local result = setmetatable(plain, {})
    reached = true
    return result
end)
print(ok, reached)
--@ table_compared_with_itself
local calls = 0
local function alternate()
    calls += 1
    return calls % 2 == 1
end
local strange = setmetatable({}, { __lt = alternate, __eq = alternate })
local function less(value)
    local result = "none"
    if value < value then
        result = "less"
    end
    if value < value then
        return result
    end
    return "then not " .. result
end
local function same(value)
    local result = "none"
    if value == value then
        result = "same"
    end
    if value == value then
        return result
    end
    return "then not " .. result
end
print(less(strange))
print(same(strange))
print(calls)
--@ until_reads_looked_up_local
local parent = { count = 0 }
function parent:FindFirstChild(name)
    self.count += 1
    return if self.count >= 3 then name else nil
end
repeat
    local found = parent:FindFirstChild("Door")
    print(parent.count, found)
until found
print("done", parent.count)
