--@ callee_after_value
local callback = function(x)
    print("old", x)
end
local source = setmetatable({}, {
    __index = function()
        callback = function(x)
            print("new", x)
        end
        return 1
    end,
})
local v = source.k
callback(v)
--@ field_read_after_value
local state = { count = 1 }
local source = setmetatable({}, {
    __index = function()
        state.count = 10
        return 1
    end,
})
local v = source.k
print(state.count + v)
--@ key_effect_order
local order = {}
local source = setmetatable({}, {
    __index = function(_, key)
        table.insert(order, key)
        return key
    end,
})
local function make()
    local t = {}
    t.a = 1
    t.b = 2
    t.c = 3
    local v = source.value
    t[source.key] = v
    return t
end
print(make().key, table.concat(order, ","))
--@ key_reads_temporary
local function make(source)
    local t = {}
    t.a = source.a
    t.b = source.b
    t.c = source.c
    local k = source.name
    t[k] = k
    return t
end
local t = make({ a = 1, b = 2, c = 3, name = "z" })
print(t.a, t.b, t.c, t.z)
--@ list_call_adjusted
local function two()
    return 1, 2
end
local function count(...)
    return select("#", ...)
end
local list = { count((two())), 7, (two()) }
print(#list, list[1], list[2], list[3])
--@ list_then_key
local function build(k)
    local t = { 10, 20, 30 }
    t[k] = 99
    return t
end
print(table.concat(build(2), ","), table.concat(build(4), ","))
--@ local_named_as_global
print("a")
local write = print
local print = function(s)
    return s .. "!"
end
write(print("b"))
--@ parameter_snapshot
local function step(p)
    local function bump()
        p += 1
    end
    if p then
        local old = p
        bump()
        print(old, p)
    end
end
step(1)
--@ recursive_reassigned_function
local function pick(flag)
    local f
    f = function(n)
        if n == 0 then
            return "base"
        end
        return f(n - 1)
    end
    if flag then
        f = function()
            return "swapped"
        end
    end
    return f
end
print(pick(false)(2), pick(true)(2))
--@ repeat_continue_until_local
local n = 0
repeat
    local done
    n += 1
    if n == 1 then
        print("skip")
        continue
    end
    done = n >= 3
    print(n, done)
until done
--@ store_target_after_value
local box = {}
local source = setmetatable({}, {
    __index = function()
        box = {}
        return 5
    end,
})
local function store()
    local v = source.k
    box.y = v
end
local old = box
store()
print(old.y, box.y)
--@ until_reads_field_temporary
local names = { "first", "second", "third" }
local n = 0
local last
repeat
    n += 1
    local t = {}
    t.x = n
    t.y = 1
    t.z = 2
    local v = n * 2
    t[names[n]] = v
    last = t
until v >= 4
print(n, last.x, last.second)
--@ a store of a line is written again by a call or a metamethod after it
local function counts(size)
    local width, height, area = 0, 0, 0
    local function measure()
        height = -1
        if size > 3 then
            error("too large")
        end
        return size * 6
    end
    width = size height = size * 3 area = measure()
    return width, height, area
end
local function looks(size)
    local width, height, area = 0, 0, 0
    local known = setmetatable({}, {
        __index = function(_, key)
            height = 100 + key
            return key * 2
        end,
    })
    width = size height = size + 2 area = known[size]
    return width, height, area
end
local function apart(size)
    local width, height, area = 0, 0, 0
    local function measure()
        return size * 6
    end
    width = size height = size * 3 area = measure()
    return width, height, area
end
for size = 1, 4 do
    print(size, pcall(counts, size))
    print(looks(size))
    print(apart(size))
end
--@ two temporaries of one name feed the stores below them
local function step(left, right, start)
    local first, second, third = start, 0, 0
    local held = left * 2
    local held = first - right
    third = second + 1
    first = held
    second = held
    return first, second, third
end
local function turn(left, right)
    local held = left
    local held = right + held
    left = held
    right = held * 2
    return left, right
end
for index = 1, 4 do
    print(step(index, index + 1, index * 3))
    print(turn(index, 5))
end
--@ returned locals are read after the call that writes them
local function called(size)
    local first, second, third = 0, 0, 0
    local function change()
        second = size * 100
        return 3
    end
    first = size + 2
    second = size
    third = change() + second
    return first, second, third
end
local function looked(size)
    local first, second = size, 0
    local known = setmetatable({}, {
        __index = function(_, key)
            first += 3
            return #key
        end,
    })
    second = known.four + second
    return first, second
end
local function untouched(size)
    local first, second = size, 0
    local other = 0
    local function change()
        other += 1
        return other
    end
    second = change() + second
    return first, second
end
for size = 0, 2 do
    print(called(size))
    print(looked(size))
    print(untouched(size))
end
--@ a function statement stores in the variable around a hidden one
local pick = function(value)
    return value + 1
end
local function outside(scale)
    do
        local pick
        function pick(value)
            return value * scale
        end
        print(pick(3))
    end
    function pick(value)
        return value * 100
    end
    return pick(scale)
end
local function inside(scale)
    local pick
    function pick(value)
        return value * scale
    end
    return pick(scale)
end
print(pick(1), inside(2), pick(1))
print(outside(2), pick(1))
local shown = 1
local function store(value)
    do
        local shown = value
        print(shown)
    end
    function shown()
        return value
    end
end
store(4)
print(type(shown), shown())
