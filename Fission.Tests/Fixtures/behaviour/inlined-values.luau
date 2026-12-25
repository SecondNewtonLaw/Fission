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
--@ arms-that-return-early
local log = {}
local function note(...)
    table.insert(log, table.concat({ ... }, ","))
end
local files = { a = "one" }
local function clear(target, wanted)
    local script
    if target == "a" then
        script = files[wanted]
        if not script then
            note("no", wanted)
            return
        end
    else
        script = "other " .. target
    end
    local job = function()
        note(target, script)
    end
    note("run")
    job()
end
local function pick(a, b, x)
    if a then
        x = b and 1
        if x then
            return x
        end
    else
        x = 2
    end
    note(tostring(x))
    note(tostring(x))
    return nil
end
local function deep(a, b, c)
    local kept = 0
    if a then
        kept = 1
        if b then
            note("b")
            if c then
                return "c"
            end
            kept = 2
        end
    elseif b then
        return "b"
    else
        kept = 3
    end
    note("kept", kept)
    kept += 1
    return kept
end
local function events(event, state)
    if event == "load" then
        local ok, err = pcall(error, state)
        if not ok and state then
            note("failed", tostring(err))
        end
        if state == 1 then
            return
        end
    elseif event == "end" then
        local ok, err = pcall(tostring, state)
        note(tostring(ok), tostring(err))
    end
    note("done", event)
end
clear("a", "a")
clear("a", "b")
clear("z")
for i = 0, 7 do
    local a, b, c = i % 2 == 1, i // 2 % 2 == 1, i // 4 == 1
    note(tostring(pick(a, b)))
    note(tostring(deep(a, b, c)))
end
for _, event in { "load", "end", "x" } do
    events(event, 1)
    events(event, 2)
    events(event)
end
print(table.concat(log, ";"))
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
--@ conditions-that-call
local log = {}
local answers = {}
local at = 0
local function f(tag)
    at += 1
    table.insert(log, tag)
    return answers[(at - 1) % #answers + 1]
end
local function show(value)
    table.insert(log, tostring(value))
end
local function run(a, b, c)
    local one = a.x == 0 and b.y == 5
    show(one)
    local two = a.x == 0 and b.y == 5 and c.z == 6
    show(two)
    local three = a.x == 0 and f("3") and c.z == 6
    show(three)
    local four = a.x == 0 and f("4") == 5 and f("4b") == 6
    show(four)
    local five = a.x == 0 or f("5") == 5
    show(five)
    local six = (a.x == 0 or f("6") == 5) and f("6b") == 1
    show(six)
    local seven = a.x == 0 and not f("7")
    show(seven)
    local eight = a.x == 0 and f("8") ~= 5
    show(eight)
    local nine = f("9") and f("9b") ~= 5
    show(nine)
    show(if a.x == 0 then true else false)
    show(if f("10") then true else false)
    show(if f("11") == 5 then false else true)
    return a.x == 0 and f("12") ~= 5
end
for _, set in { { 5, 6 }, { false, 1, 5 }, { 1 }, { false } } do
    answers = set
    for x = 0, 1 do
        for y = 5, 6 do
            show(run({ x = x }, { y = y }, { z = 6 }))
        end
    end
end
print(at, table.concat(log, " "))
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
--@ flags-tested-by-the-caller
local held = { b = "zed" }
local locks = { a = 0, b = 0 }
local out = {}
local function check(id, owner)
    if id == "x" then
        error("bad", 0)
    end
    if held[id] then
        owner(held[id])
        return false
    end
    return true
end
local function try(id)
    local got = false
    local owner
    local ok, message = pcall(function()
        got = check(id, function(o) owner = o end)
    end)
    if not ok then
        return false, message
    end
    if not got then
        return false, "held by " .. tostring(owner)
    end
    return true
end
local function beat(locks, now)
    for _, id in { "a", "b" } do
        local ok = try(id)
        if ok then
            locks[id] = now
        end
    end
end
local function join(player)
    local id = player.id
    local granted, reason = try(id)
    if not granted then
        table.insert(out, "in use: " .. tostring(reason))
        return
    end
    locks[id] = 1
end
beat(locks, 7)
join({ id = "a" })
join({ id = "b" })
join({ id = "x" })
print(locks.a, locks.b, table.concat(out, ";"))
--@ guards-whose-result-is-dropped
local sent = {}
local ready = { a = true }
local function send(id, state)
    if not ready[id] then
        return false
    end
    table.insert(sent, id .. ":" .. state)
    return true
end
local function show(id, command)
    send(id, command or "state")
    table.insert(sent, "shown " .. tostring(command))
end
local function both(id, extra)
    send(id, "one")
    send(id, extra or "two")
    return #sent
end
show("a")
show("a", "go")
show("b", "go")
print(both("a"), both("b"), both("a", "three"))
print(table.concat(sent, ","))
--@ helpers-inside-conditions
local calls = 0
local function secret(value)
    calls += 1
    return value == "hidden"
end
local function Plain(value)
    return not secret(value)
end
local function PlainString(value)
    return Plain(value) and type(value) == "string" and value ~= ""
end
local function use(key, name)
    print("use", key, name)
end
local function Queue(key, name)
    if not PlainString(key) or not PlainString(name) then
        return
    end
    use(key, name)
end
local function One(key, name)
    if PlainString(key) then
        use(key, name)
    end
    local x = PlainString(name)
    return x, PlainString(key)
end
local function Busy(state)
    if state.busy and state.busy("p") then
        return true
    end
end
local function Scan(state, event)
    if event == "load" then
        if state.db and not Busy(state) then
            print("scan", state.name)
        end
    elseif event == "end" then
        print("end", state.name)
    end
end
for _, key in { "k", "", "hidden", 5 } do
    for _, name in { "n", "", "hidden" } do
        Queue(key, name)
        print(One(key, name))
    end
end
for _, event in { "load", "end", "other" } do
    Scan({ name = 1, db = true }, event)
    Scan({ name = 2 }, event)
    Scan({ name = 3, db = true, busy = function() return true end }, event)
    Scan({ name = 4, db = true, busy = function() return false end }, event)
end
print(calls)
--@ late-reads-of-captured-locals
local snapshot = { ok = true, count = 0 }
local clock = 0
local log = {}
local function now()
    clock += 1
    return clock
end
local function publish(tag)
    snapshot.updated = now()
    table.insert(log, tag .. snapshot.updated .. tostring(snapshot.error))
end
local function change(data)
    if data then
        snapshot = data
    end
    publish("c")
end
local function describe(kind, x)
    return "<" .. kind .. (x or "") .. ">"
end
local function run(argv)
    local ok = pcall(function()
        if argv.fail then
            snapshot.error = argv[1]
            publish("f")
            error("x")
        end
    end)
    if not ok then
        snapshot.error = describe("no")
        publish("r")
    end
end
local function set(key, value)
    run({ "set", key, tostring(value), fail = value == nil })
end
local function command(cmd)
    if cmd.action == "refresh" then
        run({ "status" })
    elseif cmd.action == "toggle" then
        run({ "toggle", fail = true })
    elseif cmd.action == "set" and cmd.key then
        set(cmd.key, cmd.value)
    end
end
publish("m")
change({ count = 1 })
publish("n")
change()
for _, cmd in {
    { action = "refresh" }, { action = "toggle" }, { action = "set" }, { action = "set", key = "k" }, { action = "set", key = "k", value = 1 }, {},
} do
    command(cmd)
end
print(table.concat(log, ";"), clock, snapshot.count)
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
--@ result-is-an-argument
local trace, calls = {}, 0
local function check(tag, cond)
    table.insert(trace, tag .. (if cond then "1" else "0"))
    return cond
end
local function rhs(v)
    calls += 1
    print("R" .. calls)
    return v
end
local function flip(tag, value)
    if tag == "n" then
        return value
    end
    print(tag)
    return value
end
local function f(v, t)
    if check("z", v == 0) then
        print(1)
    end
    if check("n", v < 0) and check("e", v % 2 == 0) or check("h", v > 5) and not check("m", v % 5 == 0) then
        print(2)
    end
    local x = check("p", v > 5)
    print(x, check("q", v > 6), check("c", v .. "a"))
    local y = v > 3
    check("y", y)
    print(y, not y)
    t[v] = 1
    t[v] += check("r", 5)
    t.x = check("s", v)
    v = check("v", v + 1)
    print(flip("n", v), flip("k", v * 2), flip("w", 5))
    return check("u", v > 9)
end
for v = -2, 11 do
    print(f(v, {}))
end
print(table.concat(trace, ","))
local buckets = { a = 10, b = "s", c = { d = 4 } }
local function bucket()
    calls += 1
    print("O" .. calls)
    return buckets
end
local function key(k)
    calls += 1
    print("K" .. calls)
    return k
end
local function compound(k)
    bucket()[key("a")] += rhs(5)
    bucket()[key("a")] *= rhs(2)
    bucket()[key("b")] ..= rhs("_ok")
    bucket()[key(k)] ..= rhs("_ok") .. rhs(k) .. calls
    buckets[key(k)] ..= rhs("x")
    bucket().c.d -= rhs(1)
    bucket().c[key("d")] //= rhs(2)
    bucket().b ..= key("!")
    rhs(5)
    rhs(key(k))
    rhs(bucket().a)
    buckets.a = rhs(7)
    return rhs(6)
end
print(compound("b"), buckets.a, buckets.b, buckets.c.d)
--@ results-after-a-loop
local s, t = 5, 1
local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function f(x)
    if x > 40 then
        error("e", 0)
    end
    return x * 2
end
local function g(ok, a, b)
    return if ok then a + b else 7
end
local passes = 0
while passes < 6 do
    passes += 1
    local ok, fault = pcall(f, s)
    s = g(ok, fault, fault)
end
local p, q = pair(s)
t = (t * 3 + (q or 4)) % 9973
print(s, t, p)
for i = 1, 3 do
    local a, b = pair(i)
    s += a * b
end
local c, d = pair(s)
print(d, c)
c, d = pair(d)
print(c, d)
--@ tables-made-for-a-loop
local x, y, n = 3, 4, 0
local function check(k, v)
    n += 1
    print(k, v, n)
end
local function each(t)
    local i = 0
    return function()
        i += 1
        if t[i] then
            return i, t[i]
        end
        return nil
    end
end
for k, v in { [1] = x, [2] = y } do check(k, v) end
for k, v in pairs({ a = x }) do check(k, v) end
for k, v in pairs({ x, y }) do check(k, v) end
for k, v in ipairs({ x, y }) do check(k, v) end
for k, v in each({ x, y }) do check(k, v) end
for k, v in pairs({ select(2, x, y, 9) }) do check(k, v) end
for k, v in pairs({}) do check(k, v) end
for k, v in {} do check(k, v) end
local t = { n, 2 }
for k, v in pairs(t) do
    n += v
end
local w = { n, 2 }
for k, v in w do
    n += k * v
end
print(n)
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
--@ defaults-chosen-by-constants
local colors = { sand = 1, wood = 2 }
local made = {}
local function make(class, name, parent)
    local instance = { class = class }
    instance.Name = name
    instance.Parent = parent
    table.insert(made, instance)
    return instance
end
local function block(parent, name, size, color, class, material, solid)
    local part = make(class or "Part", name, parent)
    part.Size = size
    part.Color = colors[color]
    part.Material = material or "Stone"
    part.Solid = solid == true
    return part
end
local function box(parent, name, w, h, color, class, material, solid)
    return block(parent, name, w * h, color, class, material, solid)
end
block("p", "a", 1, "sand")
block("p", "b", 2, "wood", "Wedge")
block("p", "c", 3, "wood", nil, "Oak")
block("p", "d", 4, "none", nil, nil, true)
box("q", "e", 2, 3, "sand")
box("q", "f", 2, 4, "wood", "Wedge", "Oak", true)
for _, class in { "x", false } do
    block("r", "g", 5, "sand", class)
    box("r", "h", 5, 1, "wood", nil, class, class)
end
for _, part in made do
    print(part.class, part.Name, part.Parent, part.Size, part.Color, part.Material, part.Solid)
end
--@ functions-passed-to-helpers
local bit_and, bit_or, bit_xor = bit32.band, bit32.bor, bit32.bxor
local bit_lshift, bit_rshift = bit32.lshift, bit32.rshift
local function F(x, y, z)
    return bit_or(bit_and(x, y), bit_and(-x - 1, z))
end
local function H(x, y, z) return bit_xor(x, bit_xor(y, z)) end
local function mix(func, a, b, c, d, x, s, ac)
    a = bit_and(a + func(b, c, d) + x + ac, 0xffffffff)
    return bit_or(bit_lshift(bit_and(a, bit_rshift(0xffffffff, s)), s), bit_rshift(a, 32 - s)) + b
end
local function go(a, b, c, d, X, C)
    a = mix(F, a, b, c, d, X[0], 7, C[1])
    d = mix(F, d, a, b, c, X[1], 12, C[2])
    c = mix(H, c, d, a, b, X[0], 17, C[1])
    b = mix(H, b, c, d, a, X[1], 22, C[2])
    return a, b, c, d
end
print(go(1, 2, 3, 4, { [0] = 5, 6 }, { 7, 8 }))
print(go(0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, { [0] = 0x80, 0 }, { 0xd76aa478, 0xe8c7b756 }))
local calls = 0
local function twice(func, a, b)
    a = a + func(b, a, b) + 5
    return a * b
end
local function plain(x, y, z)
    calls += 1
    return x * y + z
end
local function run(a, b)
    a = twice(plain, a, b)
    return a, twice(plain, b, 2)
end
print(run(1, 2), run(3, 4), calls)
local function bytes(i)
    local f = function(s) return string.char(bit_and(bit_rshift(i, s), 255)) end
    return f(0) .. f(8) .. f(16) .. f(24)
end
print(bytes(0x64636261), bytes(0x31323334))
--@ helpers-with-exits-in-tests
local grid = buffer.fromstring(string.rep("\1", 12) .. "\0\1\0\1")
local function IsWalkable(Walkable, Width, Height, X, Y)
    if X < 0 or X >= Width or Y < 0 or Y >= Height then
        return false
    end
    return buffer.readu8(Walkable, Y * Width + X) ~= 0
end
local function Jump(Walkable, Width, Height, Nx, Ny)
    if not IsWalkable(Walkable, Width, Height, Nx, Ny) then
        return -1
    end
    return Nx
end
local function Jump2(Walkable, Width, Height, X, Y, Dx, Dy)
    if Dx ~= 0 and Dy ~= 0 then
        if not IsWalkable(Walkable, Width, Height, X + Dx, Y) or not IsWalkable(Walkable, Width, Height, X, Y + Dy) then
            return -1
        end
    end
    return X
end
local function Jump3(Walkable, Width, Height, X, Y, Dx, Dy)
    if (not IsWalkable(Walkable, Width, Height, X - Dx, Y - 1) and IsWalkable(Walkable, Width, Height, X, Y - 1))
        or (not IsWalkable(Walkable, Width, Height, X - Dx, Y + 1) and IsWalkable(Walkable, Width, Height, X, Y + 1))
    then
        return Y * Width + X
    end
    return -5
end
local function Walk(Walkable, Width, Height, X, Y, Dx, Dy)
    local steps = 0
    while true do
        local Nx, Ny = X + Dx, Y + Dy
        if not IsWalkable(Walkable, Width, Height, Nx, Ny) then
            return steps
        end
        if Dx ~= 0 and Dy ~= 0 and (not IsWalkable(Walkable, Width, Height, Nx, Y) or not IsWalkable(Walkable, Width, Height, X, Ny)) then
            return -steps
        end
        X, Y = Nx, Ny
        steps += 1
    end
end
local out = {}
for y = -1, 4 do
    for x = -1, 4 do
        for d = -1, 1 do
            table.insert(out, Jump(grid, 4, 4, x, y) + Jump2(grid, 4, 4, x, y, d, 1) * 10 + Jump3(grid, 4, 4, x, y, d, 1) * 100)
            table.insert(out, Walk(grid, 4, 4, x, y, d, 1))
        end
    end
end
print(table.concat(out, " "))
--@ locals-in-freed-registers
local log = {}
local function g(...)
    table.insert(log, table.concat({ tostring((...)), select("#", ...) }, "/"))
end
local n = 0
local function f(x)
    n += 1
    if x == false then
        return nil
    end
    return n
end
local function run(a, c, x, y, z)
    local one = a.x == 0 and a.y == 5
    g(one)
    local two = a.x == 0 and f() or 5
    g(two)
    local three = if a.x then f() else 3
    g(three)
    local four = f()
    g(four)
    local five = a.x or f(four)
    g(five)
    local six = (if c then x else y) or z
    g(six)
    local seven = if c then f(c) else nil
    if seven then
        g(seven)
    end
    local eight = (if c then f(false) else y) or z
    g(eight, eight)
    local nine
    if c then
        nine = f(1)
    end
    g(nine, function() return nine end)
    if nine then
        g(1)
    end
    local kept = 0
    for i = 1, 3 do
        local step = if i == 2 then f() else kept
        kept = step and kept + step or 1
        g(kept)
    end
    return kept
end
for _, c in { true, false } do
    g(run({ x = 0, y = 5 }, c, nil, false, 9))
    g(run({ x = 0 }, c, 1, 2, 3))
    g(run({ y = 5 }, c, nil, nil, nil))
end
print(table.concat(log, " "))
local offline = n > 5
local lib = if offline then { Name = "lib", New = function(x) return { x } end } else nil
local other = if offline then "o" else nil
local Name = if lib then lib.Name else Name
local New = if lib then lib.New else New
local function build(x)
    return New(x)[1], Name
end
print(build(5))
if lib and other then
    print(build(other))
end
--@ closures-passed-through-helpers
local list = {}
local log = {}
local queue = {}
local function run(name, callback, delay)
    table.insert(queue, function()
        callback({ code = delay, items = { { name = name }, { name = "b" } } })
    end)
end
local function map(all, pick)
    local out = {}
    for _, v in all do
        table.insert(out, tostring(pick(v)))
    end
    return out
end
local function load(cb)
    if #list ~= 0 then
        cb(list)
    else
        run("x", function(r)
            if r.code ~= 0 then
                return cb({})
            end
            list = r.items
            return cb(r.items)
        end, #queue)
    end
end
local function rows(text, cb)
    load(function(all)
        cb(map(all, function(v)
            return v.name == text
        end))
    end)
end
local function show(text)
    if text == "" then
        rows(text, function(all)
            table.insert(log, `{text}:{table.concat(all, ",")}`)
        end)
        return
    end
    rows(text, function(all)
        table.insert(log, text .. #all .. table.concat(all, "+"))
    end)
end
show("x")
show("")
for _, job in queue do
    job()
end
show("b")
show("")
print(table.concat(log, " "), #queue, #list)
--@ fallbacks-chosen-in-helpers
local function num(v, d)
    return if type(v) == "number" and v == v then v else d
end
local function approach(cur, target, rate, dt)
    local k = 1 - math.exp(-rate * dt)
    return cur + (target - cur) * k
end
local function pick(v, d)
    local r = if type(v) == "string" then v else d
    return string.rep(r, 2)
end
local function first(a, b, c)
    return if a then a elseif b then b else c
end
local function sign(v, up, down)
    return if v > 0 then up else down
end
local function velocity(a, s, c)
    local dt = math.clamp(num(s.dt, 1 / 60), 0, 0.25)
    local mx, mz = num(a.mx, 0), num(a.mz, 0)
    local m = math.sqrt(mx * mx + mz * mz)
    if m > 1 then
        mx, mz, m = mx / m, mz / m, 1
    end
    local far = num(s.far, math.huge)
    local speed = num(c.speed, 70)
    if far > num(c.above, 60) then
        speed = num(c.boost, speed)
    end
    if a.touch then
        speed *= num(c.scale, 1)
    end
    local tx, tz = mx * speed, mz * speed
    local up = math.clamp(num(a.up, 0), -1, 1)
    local ty = up * num(c.climb, 30)
    if s.blocked and m > 0.1 then
        tx, tz = tx * 0.15, tz * 0.15
        ty = math.max(ty, num(c.lift, 24))
    end
    local low = num(c.low, 3)
    if far < low then
        ty = math.max(ty, math.min(num(c.climb, 30), (low - far) * 6))
    end
    local top = num(c.top, 260)
    if num(s.y, 0) > top then
        ty = math.min(ty, -2)
    end
    local rate = num(c.rate, 2.5)
    local vx = approach(num(s.vx, 0), tx, rate, dt)
    local vz = approach(num(s.vz, 0), tz, rate, dt)
    return vx, vz, approach(num(s.vy, 0), ty, rate * 2, dt)
end
print(velocity({ mx = 3, mz = 4 }, {}, {}))
print(velocity({ mx = 0.5, up = 4, touch = true }, { dt = 1, blocked = true, far = 1, y = 300, vx = 2 }, { scale = 2, boost = 5, rate = 1 }))
local function choices(i, s)
    pick(i.name, "none")
    local q = first(i.x, s.x, 3)
    local w = sign(s.v, 1, -1)
    return pick(s.name, "x"), q, first(i.y, 5, 4), w * sign(i.v, 2, s.u)
end
print(choices({ name = "n", v = 1 }, { v = 2, u = 7 }))
print(choices({ x = 1, y = 2, v = -1 }, { name = "m", v = -2, u = 7 }))
--@ messages-and-angles-folded
local passed = {}
local function check(name, condition, detail)
    assert(condition, `FAILED: {name} ({detail})`)
    table.insert(passed, name)
end
local function truthy(value, label)
    if not value then
        error((label or "value") .. " is missing", 0)
    end
end
local function total(...)
    local sum = 0
    for _, v in { ... } do
        sum += v
    end
    return sum
end
local function at(p, x, y, z, yaw)
    return total(p.x, total(x, y, z), math.rad(yaw or 0))
end
local function prop(kind, parent, place, opts)
    local out = {}
    for k, v in opts or {} do
        table.insert(out, `{k}={v}`)
    end
    parent[#parent + 1] = `{kind}@{string.format("%.3f", place)}[{table.concat(out, ",")}]`
    if #parent > 6 then
        return nil
    end
    return parent
end
local A, B = { c = 1 }, { c = 2 }
local function put(ctx, kind, x, y, z, yaw, opts)
    return prop(kind, ctx.p, at(ctx.h, x, y, z, yaw), opts)
end
local function build(ctx)
    put(ctx, "counter", -15.6, 1.15, 3, -90, A)
    put(ctx, "counter", -15.6, 1.15, 11, -45, B)
    put(ctx, "fridge", -15.4, 1.15, 16.6, -90)
    put(ctx, "chair", -9, 1.15, 14.6)
    ctx.q = at(ctx.h, 1, 2, 3, 60)
end
local ctx = { p = {}, h = { x = 2 } }
build(ctx)
print(table.concat(ctx.p, " "), string.format("%.3f", ctx.q))
local function run(w)
    w.n += 1
    check("first thing", w:Ask(1) == false, "in the open")
    w.n += 1
    check("second", w:Ask(2) == true, "zone")
    check("third", w:Ask(3) == nil, "twice")
    truthy(w.Main, "Main")
    truthy(w.Other)
    check("fourth", w.x, w.y)
end
local W = { n = 0 }
local function try()
    local ok, why = pcall(run, W)
    return ok, (string.gsub(tostring(why), "^.-:%d+: ", ""))
end
function W.Ask(self, k)
    if k == 1 then
        return false
    elseif k == 2 then
        return self.n > 1
    end
    return nil
end
print(try())
W.Main, W.n = 1, 0
print(try())
W.Other, W.y, W.n = 2, "why", 0
print(try())
W.x, W.n = true, 0
print(try(), table.concat(passed, ","))
--@ checks-with-nested-messages
local function show(v)
    if type(v) == "string" then
        return `"{v}"`
    end
    return tostring(v)
end
local function describe(v)
    if type(v) == "string" then
        return `"{v}"`
    end
    if type(v) == "table" then
        local out = {}
        for k, e in pairs(v) do
            table.insert(out, describe(k) .. "=" .. describe(e))
        end
        return `<{table.concat(out, ",")}>`
    end
    return tostring(v)
end
local function shallow(value, inverted)
    local function check(cond, message, want, got)
        if inverted then
            cond = not cond
        end
        if not cond then
            local text = message
            if want ~= nil or got ~= nil then
                text = text .. `\nwant {show(want)}` .. `\ngot {show(got or value)}`
            end
            print(text, 3)
        end
    end
    return {
        exist = function()
            check(value ~= nil, "to exist", "non-nil", "nil")
        end,
        none = function()
            check(value == nil, "to be nil", "nil", value)
        end,
        fun = function()
            check(type(value) == "function", "to be a function", "function", type(value))
        end,
        eq = function(x)
            check(value == x, "to be equal", x, value)
        end,
    }
end
local function deep(value, inverted)
    local function check(cond, message, want, got)
        if inverted then
            cond = not cond
        end
        if not cond then
            local text = message
            if want ~= nil or got ~= nil then
                text = text .. `\nwant {describe(want)}` .. `\ngot {describe(got or value)}`
            end
            print(text, 3)
        end
    end
    return {
        exist = function()
            check(value ~= nil, "to exist", "non-nil", "nil")
        end,
        none = function()
            check(value == nil, "to be nil", "nil", value)
        end,
        fun = function()
            check(type(value) == "function", "to be a function", "function", type(value))
        end,
        eq = function(x)
            check(value == x, "to be equal", x, value)
        end,
    }
end
for _, make in { shallow, deep } do
    for _, inverted in { false, true } do
        for _, value in { 1, "a", false } do
            local e = make(value, inverted)
            e.exist()
            e.none()
            e.fun()
            e.eq("a")
        end
        local e = make(nil, inverted)
        e.exist()
        e.none()
        e.fun()
        e.eq(nil)
    end
end
deep({ 5 }, false).none()
--@ handlers-fired-or-queued
local look = {}
function look.touch(id)
    return { id = id }
end
function look.lift(store, t)
    local id = store[t.id]
    store[t.id] = nil
    return id
end
function look.ended(store, t)
    store.last = t.id
    print("ended", t.id)
end
local function setTouch(sc, id, down)
    if down then
        sc.fired[id] = (sc.fired[id] or 0) + 1
    end
    sc.held[id] = down
end
local function onEnded(sc, t)
    local id = look.lift(sc.look, t)
    if id then
        setTouch(sc, id, false)
        print("lifted", id)
    end
    look.ended(sc.look, t)
end
local function fire(sc, handler)
    if sc.deferred then
        table.insert(sc.queue, handler)
    else
        handler()
    end
end
local function up(sc, t, first)
    local function inputEnded()
        onEnded(sc, t)
    end
    local function touchEnded()
        look.ended(sc.look, t)
    end
    if first then
        fire(sc, touchEnded)
        fire(sc, inputEnded)
    else
        fire(sc, inputEnded)
        fire(sc, touchEnded)
    end
end
local function run(sc)
    local t = look.touch(1)
    up(sc, t)
    print("a", sc.look.last)
    local u = look.touch(2)
    up(sc, u)
    up(sc, t, true)
    print("b", sc.look.last)
end
local function screen(deferred)
    return { look = { "one", "two" }, queue = {}, held = {}, fired = {}, deferred = deferred }
end
for _, deferred in { false, true } do
    local sc = screen(deferred)
    run(sc)
    for _, handler in sc.queue do
        handler()
    end
    print(#sc.queue, sc.held.one, sc.held.two, sc.look.last)
    up(sc, look.touch(3), deferred)
end
--@ helpers-with-loops
local function total(list, count)
	local sum = 0
	for i = 1, count do
		sum += list[i] or 0
	end
	return sum
end
local function mean(list, count)
	return total(list, count) / count
end
local function finish(name, value)
	print(name, value)
end
local function report(name, value)
	if value > 2 then
		finish(name .. "!", value)
	else
		finish(name, value)
	end
end
local function both(list)
	report("first", total(list, 3))
	report("mean", mean(list, 2))
	report("all", mean(list, 4))
end
both({ 1, 2, 3, 4 })
both({ 0, 0, 1, 1 })
local function grade(v)
	if v > 8 then
		return "high"
	elseif v > 4 then
		return "middle"
	else
		return "low"
	end
end
local function visit(v, seen)
	if v == 0 then
		seen("zero")
		return
	end
	if v < 0 then
		seen("below")
	elseif v < 5 then
		seen("few")
	else
		seen("many")
	end
end
for v = -1, 9, 2 do
	print(grade(v))
	visit(v - 1, print)
end
local function fallback(given, make)
	local made = given or make(function()
		return "made"
	end)
	return made()
end
print(fallback(nil, function(f)
	return f
end), fallback(function()
	return "given"
end, error))
--@ length-after-inserts
local M = {}
function M:Pair(states, cb)
	if self.count == 2 then
		local open = {}
		for key, done in pairs(states) do
			if not done then
				table.insert(open, key)
			end
		end
		if #open == 2 then
			cb("two")
		end
	else
		cb("other")
	end
end
M.Pair({ count = 2 }, { a = false, b = false }, print)
M.Pair({ count = 2 }, { a = false, b = true }, print)
M.Pair({ count = 1 }, { a = false, b = false }, print)
--@ length-after-listed-inserts
local function pick(states, cb)
	local open = {}
	for _, done in states do
		if done then
			table.insert(open, done)
		end
	end
	if #open > 0 then
		cb("some")
	end
end
pick({ 1, 2 }, print)
pick({}, print)
--@ results-kept-in-captured-locals
local function each(offsets, translate, record)
    local marks = {}
    for i = #offsets, 1, -1 do
        local offset = offsets[i]
        local position = i + offset
        table.insert(marks, function(delta)
            position += delta
            return position, i
        end)
        if offset == 0 then
            continue
        end
        offset, position = pcall(translate, offset, position, i)
        record(i, offset, position)
    end
    return marks
end
local marks = each({ 3, 0, 5, -1 }, function(offset, position, i)
    if offset < 0 then
        error("low", 0)
    end
    return offset * 10 + position + i
end, print)
for _, mark in marks do
    local ok, at, i = pcall(mark, 1)
    print(ok, ok and at, i)
end
local function clamped(p, limit)
    if p > limit then
        p = limit
    elseif p < -limit then
        p = -limit
    end
    return p, limit
end
local function turn(cam, dy)
    local pitch, limit = clamped(cam.pitch + dy * cam.smooth, cam.limit)
    cam.pitch = pitch
    return string.format("%d of %d", pitch, limit)
end
local cam = { pitch = 0, smooth = 2, limit = 9 }
for _, dy in { 3, 4, -5, -20 } do
    print(turn(cam, dy))
end
--@ several-fallbacks-returned
local ns = {}
local function shade(name, fr, fg, fb)
    local theme = ns.theme
    if theme and theme.pick then
        local r, g, b = theme.pick(name)
        if r then
            return r, g, b
        end
    end
    return fr, fg, fb
end
local function span(a, lo, hi)
    if a.from then
        return a.from, a.to
    end
    return lo, hi
end
local function use(a)
    if a.plain then
        local r, g, b = shade("muted", 0.5, 0.54, 0.63)
        return r, g, b, false
    end
    local r, g, b
    if a.good then
        r, g, b = shade("ok", 0.4, 0.8, 0.6)
    elseif a.bad then
        r, g, b = shade("bad", 0.9, 0.4, 0.4)
    end
    local s, e = span(a, 1, 9)
    print("span", s, e)
    local s2, e2 = span(a.inner, a.lo, a.hi)
    return r, g, b, s2 + e2
end
local inner = { from = 3, to = 4 }
for pass = 1, 3 do
    print(use({ plain = true }))
    print(use({ good = true, inner = inner }))
    print(use({ bad = true, from = 7, to = 8, inner = {}, lo = 5, hi = 6 }))
    print(use({ inner = inner }))
    ns.theme = pass == 1 and {} or {
        pick = function(name)
            if name ~= "bad" then
                return #name, 2, 3
            end
        end,
    }
end
--@ table-filled-in-branch
local M = {}
function M:Pair(states, cb)
	if self.count == 2 then
		local open = {}
		for key, done in pairs(states) do
			if not done then
				table.insert(open, key)
			end
		end
		if #open == 2 then
			cb("two")
		end
	else
		cb("other")
	end
end
function M:Append(states, cb)
	if self.count == 2 then
		local open = {}
		for _, done in ipairs(states) do
			if not done then
				open[#open + 1] = done
			end
		end
		if #open == 2 then
			cb("two")
		elseif #open == 0 then
			cb("none")
		end
	else
		cb("other")
	end
end
function M:Raw(states, cb)
	local open = {}
	if self.count == 2 then
		for i, done in states do
			if done then
				continue
			end
			rawset(open, #open + 1, i)
		end
	end
	if #open ~= 2 then
		cb("not two")
		return
	end
	cb("two")
end
function M:Through(states, cb)
	local open = {}
	local function add(key)
		table.insert(open, key)
	end
	for key, done in pairs(states) do
		if not done then
			add(key)
		end
	end
	if #open == 2 then
		cb("two")
	end
	open = {}
	if #open == 0 then
		cb("empty")
	end
end
function M:Fields(states, cb)
	local seen = { open = {}, closed = {} }
	for key, done in pairs(states) do
		local list = if done then seen.closed else seen.open
		table.insert(list, key)
	end
	if #seen.open == 2 then
		cb("two")
	elseif #seen.closed > 0 then
		cb("closed")
	else
		cb("few")
	end
end
function M:Count(states, cb)
	if self.count == 2 then
		local open = 0
		local last
		for key, done in pairs(states) do
			if not done then
				open += 1
				last = key
			end
		end
		if open == 2 then
			cb("two")
		elseif last then
			cb("last " .. tostring(open))
		end
	else
		cb("other")
	end
end
local log = {}
local function cb(text)
	log[#log + 1] = text
end
for _, name in { "Pair", "Append", "Raw", "Through", "Fields", "Count" } do
	for count = 1, 2 do
		for _, states in { {}, { false }, { false, false }, { false, true }, { true, false, false }, { true, true }, { false, false, false } } do
			M[name]({ count = count }, states, cb)
			log[#log + 1] = "|"
		end
	end
	print(name, table.concat(log, " "))
	table.clear(log)
end
--@ typed-ranges-scaled
local function word(b)
    local s = b.state
    s = bit32.bxor(s, bit32.lshift(s, 13))
    s = bit32.bxor(s, bit32.rshift(s, 17))
    b.state = s
    return s
end
local function uniform(b: any, low: number, high: number): number
    local upper = bit32.rshift(word(b), 5)
    local lower = bit32.rshift(word(b), 6)
    return low + (high - low) * ((upper * 67108864 + lower) / 9007199254740992)
end
local function pair(b, limit: number)
    local x = uniform(b, -limit, limit)
    local y = uniform(b, -limit, limit)
    return { x, y }
end
local function length(b)
    local x = uniform(b, -1, 1)
    local y = uniform(b, 0, 1)
    return math.sqrt(x * x + y * y)
end
local function run(limit)
    local b = { state = 5 }
    local out, more = {}, {}
    for i = 1, 5 do
        out[i] = uniform(b, -8, 8)
        more[i] = pair(b, 4096)
    end
    return out, more, length(b), pair(b, limit)
end
local out, more, size, last = run(3)
print(table.concat(out, " "))
for _, p in more do
    print(p[1], p[2])
end
print(size, last[1], last[2])
--@ a function called in place adds a value that is no number
local function sum(value, count)
    local total = 0
    for index = 1, count do
        total += (function()
            local held = 1
            held = value
            return 1 + held
        end)()
    end
    return total
end
local function join(value, count)
    local total = 0
    for index = 1, count do
        total = total + (function()
            local held = 1
            held = value
            return held + 1
        end)()
    end
    return total
end
print((pcall(sum, "ab", 3)), (pcall(join, "ab", 3)))
print(sum(4, 3), join(4, 3), sum("7", 2))
