--@ constant_arm_scope
-- the arm of a test that is always decided keeps its locals to itself
local x = "outer"
local limit = 3
if limit > 2 then
    local x = "inner"
    print(x, #x)
end
print(x)

local function pick()
    local out = {}
    local mode = 1
    if mode == 2 then
        out[1] = "two"
    else
        local x = "arm"
        out[1] = x
    end
    out[2] = x
    return table.concat(out, ",")
end
print(pick())

local n = 0
repeat
    local stop = n >= 2
    if limit ~= 4 then
        local stop = "shadow"
        n += #stop - 5
    end
until stop
print(n)
--@ constant_nan_test
-- no comparison but ~= holds for a NaN
local nan = 0 / 0
if nan == nan then
    print("equal")
else
    print("differs")
end
if nan ~= nan then
    print("unequal")
end
print(nan < 1, nan >= 1, 1 / 0 > 1e308, -1 / 0 < 0)
--@ empty_then_arms
-- the test runs even when nothing depends on it, and an arm that does nothing is not a program error
local count = 0
local function probe(v)
    count += 1
    return v
end
if probe(true) then
else
    print("no")
end
if probe(false) then
else
    print("else of false")
end
if probe(nil) then
end
if probe(1) and probe(false) then
elseif probe(2) then
    print("second")
end
print(count)
--@ function_body_operators
-- operators inside a function body do not depend on the operator the function stands under
local function apply(f, ...)
    return f(...)
end
local base = 2
local value = -apply(function(a, b)
    return a - (b - base), a ^ b
end, 5, 3) * 3
print(value)
local text = "x" .. apply(function(a)
    local r = a and base + 1 or 0
    return r * (r + 1)
end, true) .. "y"
print(text, not apply(function(a)
    return a == base or a > 5
end, 3))
--@ leaving_blocks
-- nothing may follow the statement that leaves a block, yet what follows the block still runs
local function find(list, wanted)
    for index, value in ipairs(list) do
        do
            if value == wanted then
                do
                    return index, "found"
                end
            end
        end
        if value == "skip" then
            continue
        end
        if value == "stop" then
            do
                break
            end
        end
        list[index] = value .. "!"
    end
    return nil, "missing"
end
local list = { "a", "skip", "b", "stop", "c" }
print(find(list, "b"))
print(find(list, "c"))
print(table.concat(list, " "))
do
    local function early()
        do
            return "early"
        end
    end
    print(early())
end
--@ library_replaced
-- the library table is replaced through several targets and through a call's results
local far = vector.create(1 / 0, 1, 2)
local small = vector.create(4, 5, 6)
local function swap()
    return { huge = 7, floor = 8 }, { create = 9 }
end
local kept = math
math, vector = swap()
print(math.huge, math.floor, vector.create)
print(far.x == 1 / 0, far.y, small.z)
math = kept
print(math.floor(2.5))
--@ native_values
-- the attribute belongs to the function it stands before
local double = @native function(x)
    return x * 2
end
local ops = {
    add = @native function(a, b)
        return a + b
    end,
    keep = function(a)
        return a
    end,
}
@native
local function sum(...)
    local total = 0
    for _, v in { ... } do
        total = ops.add(total, v)
    end
    return total
end
print(double(4), ops.add(1, 2), ops.keep("k"), sum(1, 2, 3))
print((@native function(x)
    return x + 1
end)(9))
--@ paren_statements
-- a statement that opens with `(` must not become the arguments of what stands above it
local log = {}
local function note(v)
    log[#log + 1] = tostring(v)
    return note
end

local function first(flag)
    local pick = flag and note or nil
    ;(pick or note)("a")
    local a, b = note, note
    ;(flag and a or b)("b")
    ;(function(x)
        note("c" .. x)
    end)(1)
end

do
    local t = { f = note }
    t.g = t.f
    ;(t.g or t.f)("d")
end
;(note("e"))("f")
first(true)
first(false)
print(table.concat(log, " "))
--@ unread_lookups
-- a value nobody reads is still looked up
local seen = {}
local probe = setmetatable({}, {
    __index = function(_, key)
        seen[#seen + 1] = key
        return key
    end,
    __len = function()
        seen[#seen + 1] = "len"
        return 4
    end,
})
local function run(p)
    local _ = p.first
    local _ = #p
    local _ = p.second .. p.third
    local a = p.fourth
    return a
end
print(run(probe))
print(table.concat(seen, " "))
--@ vector_rebound
-- a vector constant used where `vector` and `math` mean something else
local origin = vector.create(1, 2, 3)
local far = vector.create(1 / 0, 2, 3)

local function inside(math, vector)
    return origin.y + math, far.x > math, vector
end
print(inside(5, "v"))

do
    local vector, math = { create = function() return "wrong" end }, { huge = 0 }
    print(origin.x, origin.z, far.x > 1e308, vector.create(), math.huge)
end
