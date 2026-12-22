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
