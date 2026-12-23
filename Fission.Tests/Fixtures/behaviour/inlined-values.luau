--@ arguments-spread-and-unread
local calls = 0
local function probe(count)
    calls += 1
    print("probe", count, calls)
    return table.unpack({ calls, count, "third", "fourth" }, 1, count)
end
local function optional(id, name, unread)
    if id and name then print(id, name) else print("no " .. tostring(id)) end
end
local function plain(a, b, c)
    print(a, b, c, a)
    print(c)
end
local function never() end
local function f(...)
    optional(...)
    plain(1, ...)
    never(...)
    local a, b, c = ...
    plain(a, b, c)
    print(select("#", ...), b)
end
optional(probe(1))
optional(5, "here")
optional(probe(1), probe(2))
optional(probe(4), probe(2), probe(3))
local unused = probe(2)
optional(probe(1), 5)
print(1)
plain(5, probe(2))
plain(probe(4))
plain(5, (probe(2)))
plain(probe(2), nil)
never(probe(2), probe(1))
local a, b, c = probe(9)
plain(a, b, c)
print(b)
local function check(value)
    assert(typeof(value) == "string" or value == 5, "value is a " .. typeof(value))
    print(value)
end
check("abc")
check(5)
check(tostring(probe(1)))
print((pcall(check, nil)))
f(1, 2, 3, 4)
f()
f(nil, "x")
--@ calls-inlined-with-constants
local function expect(actual, expected, what)
    if actual ~= expected then
        error(`{what}: expected {expected}, got {actual}`, 2)
    end
    print(what, "ok")
end
local function label(kind, id, x)
    return `<{kind}:{id}> {x}%`
end
local function path(a, b, c)
    return "[" .. a .. "/" .. b .. "] " .. c
end
local function failure(callback)
    local ok, message = pcall(callback)
    print(ok, (string.gsub(tostring(message), "^[^:]*:%d+: ", "")))
end
local count = 0
local function next_(step)
    count += step
    return count
end
local function show(flag, unused, text)
    if flag then
        print(text, flag)
    end
end
local fallback = { name = "fallback" }
local function pick(a, b)
    print((a or fallback) == fallback, b and fallback ~= nil, count)
end
local function load_(id, parent)
    local ok, result = pcall(next_, id)
    if ok and result then
        print("loaded", id, parent or "nowhere")
    else
        print("asset " .. tostring(id) .. " failed")
    end
end
expect(next_(1), 1, "first")
expect(next_(2), 3, "100% second")
failure(function()
    expect(next_(1), "a", "%* third")
end)
failure(function()
    expect(next_(1), nil, "")
end)
print(label("tag", 7, next_(1)), label("tag", "%*", "r"), label(next_(1), "%", 2))
print(path("k", "v", next_(1)), path(next_(1), "v", "w"), path("", "n", "o"))
show(next_(1), next_(10), next_(100))
show(next_(1), 5, "text")
show(false, next_(1), next_(1))
show(nil, nil, "none")
pick("s", 2)
pick()
pick(false, true)
pick(next_(1), false)
load_(5)
load_(6, "here")
load_("x")
local function choose(known)
    local t = { a = known or label("a", "b", "c"), b = known and path("x", "y", "z") }
    return t.a, t.b
end
print(choose())
print(choose("known"))
print(count)
--@ equality-with-constants
local function same(a, b)
    if a == b then
        print(a, "same")
    end
    return a ~= b
end
local n = 0
local function g()
    n += 1
    return ({ "k", 5, nil, true, false, "q" })[n % 7 + 1], n
end
for _ = 1, 7 do
same(g(), "k")
same("k", g())
same(g(), 5)
same(5, g())
same(nil, g())
same(g(), true)
local x = same(false, g())
local y = same(g(), nil)
print(x, y, same("q", g()))
end
--@ nested-constructors
local log = {}
local function note(value)
    table.insert(log, tostring(value))
    return value
end
local function new(class)
    note(class)
    return function(props)
        local keys = {}
        for key in props do
            table.insert(keys, tostring(key))
        end
        table.sort(keys)
        note(class .. "(" .. table.concat(keys, " ") .. ")")
        props.class = class
        return props
    end
end
local function computed(callback)
    note("computed")
    return callback() or 0
end
local children = { "children" }
setmetatable(children, { __tostring = function() return "children" end })
local function build(props, ...)
    local color = note("color")
    return new("Frame")({
        Name = note(props.label),
        Size = note(1),
        [children] = props.slot and props.slot(color) or {
            new("Layout")({ Padding = note(4), Order = "x" }),
            props.icon and new("Icon")({
                Name = "Icon",
                [children] = { props.icon and new("Image")({ Image = props.icon, Color = note("c") }) },
            }),
            new("Text")({
                Color = note("t"),
                Text = computed(function()
                    return props.label .. color
                end),
                Size = "last",
            }),
            ...,
        },
    })
end
local function dump(value, depth)
    if type(value) ~= "table" or value == children then
        return tostring(value)
    end
    local parts = {}
    for key, item in value do
        table.insert(parts, dump(key) .. "=" .. dump(item))
    end
    table.sort(parts)
    return "{" .. table.concat(parts, ",") .. "}"
end
for _, props in {
    { label = "a" },
    { label = "b", icon = "i" },
    { label = "c", slot = function(color) return note(color) end },
    { label = "d", slot = function() return nil end, icon = "j" },
} do
    print(dump(build(props, note("extra"), 5)))
    print(table.concat(log, ";"))
    table.clear(log)
end
local function chosen(p)
    local value = p.a and new("A")(p.b and note({ 2 }) or {})
    local list = p.a and { p.b and note(3), note(4) } or note(5)
    local field = { B = note(6), C = p.b and computed(function() return p.a end), D = note(7) }
    return value, list, field
end
for _, p in { {}, { a = 1 }, { b = 2 } } do
    local ok, value, list, field = pcall(chosen, p)
    print(ok, ok and dump(value), ok and dump(list), ok and dump(field))
    print(table.concat(log, ";"))
    table.clear(log)
end
--@ wrappers-of-open-calls
local calls = 0
local function wrap(count)
    print("probe", count)
    return table.unpack({ count, "third" }, 1, count)
end
local a = wrap(1)
print(1)
local b, c = wrap(2)
wrap(3)
if wrap(4) then
    print(a, b, c)
end
local t = { wrap(5), 1 }
print(#t, t[1], t[2])
