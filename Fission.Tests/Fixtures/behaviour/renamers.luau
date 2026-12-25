--@ comparator_sees_outer_names
local a, b = -2, 3
local list = { 5, 1, 4 }
table.sort(list, function(x, y)
    return x * a + b < y * a + b
end)
print(table.concat(list, " "), a, b)
table.sort(list, function(x, y)
    return x < y
end)
print(table.concat(list, " "))
--@ export_name_in_loop
export local limit = 3
local box = { limits = { 1, 2 } }
local total = 0
for _, v in box.limits do
    total += v * limit
end
do
    local limit = total * 2
    print(limit)
end
export function scaled(n)
    return n * limit
end
print(total, scaled(5))
--@ export_order
local function say(text)
    print(text)
    return text
end
export local first = say("one")
local middle = say("two")
export local last = say("three")
export function read()
    return first .. middle .. last
end
print(read())
--@ function_receiver_is_global
tally = { hits = 0 }
local function install(source)
    local t = source.tally
    function tally.bump(n)
        tally.hits += n
        return tally.hits + t.base
    end
    return t.base
end
print(install({ tally = { base = 100 } }))
print(tally.bump(1), tally.bump(2), tally.hits)
--@ function_receiver_is_upvalue
local counter = { hits = 0 }
local function install(source)
    local c = source.counter
    function counter.bump(n)
        counter.hits += n
        return counter.hits + c.base
    end
    return c.base
end
print(install({ counter = { base = 100 } }))
print(counter.bump(1), counter.bump(2), counter.hits)
--@ length_named_like_global
count = 5
local function measure(list)
    local n = #list
    count += n
    return n, count
end
print(measure({ 1, 2, 3 }))
print(measure({ 1 }))
print(count)
--@ loop_element_hides_global
local box = { prints = { 1, 2, 3 }, types = { "a", 5, true } }
local total = 0
for _, v in box.prints do
    print("item", v)
    total += v
end
for index, v in box.types do
    print(index, type(v))
end
print("total", total)
--@ method_receiver_named_self
local Node = {}
Node.__index = Node
function Node.new(name)
    return setmetatable({ name = name, parts = {} }, Node)
end
function Node:add(name)
    local self = Node.new(self.name .. "." .. name)
    self.added = true
    return self
end
function Node:watch()
    return function(other)
        return self.name .. "|" .. other.name
    end
end
local root = Node.new("root")
local leaf = root:add("leaf")
print(root.added, leaf.added, leaf.name)
print(root:watch()(leaf))
--@ method_source_captured
local function build()
    local Shape = {}
    Shape.__index = Shape
    local function describe(self)
        return "first " .. self.name
    end
    local function twice(self)
        return describe(self) .. "/" .. describe(self)
    end
    Shape.describe = describe
    Shape.twice = twice
    describe = function(self)
        return "second " .. self.name
    end
    return setmetatable({ name = "box" }, Shape)
end
local item = build()
print(item:describe())
print(item:twice())
--@ method_source_rewritten
local function build(fancy)
    local Shape = {}
    Shape.__index = Shape
    local describe = function(self)
        return "plain " .. self.name
    end
    if fancy then
        describe = function(self)
            return "fancy " .. self.name
        end
    end
    Shape.describe = describe
    return setmetatable({ name = "box" }, Shape)
end
print(build(false):describe())
print(build(true):describe())
--@ method_source_two_versions
local function build(log)
    local Shape = {}
    Shape.__index = Shape
    local step = function(self, by)
        self.at += by
        return self.at
    end
    Shape.forward = step
    log[#log + 1] = step == Shape.forward
    step = function(self, by)
        self.at -= by
        return self.at
    end
    Shape.back = step
    log[#log + 1] = step == Shape.forward
    return setmetatable({ at = 10 }, Shape)
end
local log = {}
local item = build(log)
print(item:forward(5), item:back(2), item:back(1))
print(log[1], log[2])
--@ nested_loops_unread_keys
local grid = { rows = { { cells = { 1, 2 } }, { cells = { 3 } } } }
local sum = 0
for index, row in grid.rows do
    for _, cell in row.cells do
        for _, extra in { 1, 2 } do
            sum += cell * index * extra
        end
    end
end
print(sum)
--@ parameter_kinds_meet_upvalues
local value, flag, data = 100, false, { size = 7 }
local function mix(n, on, t)
    local function inner(m, off)
        if off then
            return m + value + n
        end
        return m - value - n + t.size + data.size
    end
    if on then
        return inner(n * 2, not on)
    end
    return inner(n * 3, not on), flag
end
print(mix(1, true, { size = 2 }))
print(mix(2, false, { size = 3 }))
--@ protected_call_results
local calls = 0
local function attempt(f)
    local first, value = pcall(f)
    local function again()
        local second, other = pcall(f)
        return first, second, value, other
    end
    return again()
end
print(attempt(function()
    calls += 1
    return calls
end))
local fine, message = pcall(error, "stop", 0)
local worse, text = pcall(error, "halt", 0)
print(fine, message, worse, text)
--@ register_shared_by_captures
local function make()
    local readers = {}
    do
        local n = 1
        readers[1] = function()
            n += 1
            return n
        end
    end
    do
        local s = "x"
        readers[2] = function()
            s ..= "y"
            return s
        end
    end
    for step = 1, 2 do
        local seen = step * 10
        readers[2 + step] = function()
            seen += step
            return seen
        end
    end
    return readers
end
local readers = make()
print(readers[1](), readers[2](), readers[3](), readers[4]())
print(readers[1](), readers[2](), readers[3](), readers[4]())
--@ upvalue_then_same_name
local items = { 10, 20 }
local function run(children)
    local out = {}
    local function outer()
        return #items
    end
    for _, child in children do
        local items = child.items
        local function inner()
            return #items
        end
        out[#out + 1] = outer() .. ":" .. inner()
    end
    return table.concat(out, ",")
end
print(run({ { items = { 1 } }, { items = { 1, 2, 3 } } }))
--@ a variable the source calls `_` is read beside loops and results nothing reads
local _ = { add = function(a, b) return a + b end, n = 4 }
local function two(x) return x, x + 1 end
local function first(x)
    local a, b = two(x)
    print(a)
    return _.add(a, 1)
end
local function second(x)
    local a, b = two(x)
    return b + _.n
end
local function third(list)
    local n = 0
    for k, v in list do n = n + _.add(v, 1) end
    for k, v in list do n = n + _.add(k, 1) end
    for i = 1, 3 do n = n + _.n end
    return n
end
local function fourth()
    local s = ""
    s = s .. _.n
    s = s .. _.n
    s = s .. _.n
    return s
end
print(first(1), second(2), third({ 5, 6 }), fourth())
local ok, err = pcall(function() local x, y = two(3) return _.add(x, _.n) end)
print(ok, err)
local function fifth(x)
    local r, s, t = pcall(two, x)
    print(r, _.n)
    if x > 1 then local q, w = two(x) print(w, _.n) end
    return t
end
print(fifth(1), fifth(2))
for i = 1, 2 do local _ = i print(_) end
print(_.n)
