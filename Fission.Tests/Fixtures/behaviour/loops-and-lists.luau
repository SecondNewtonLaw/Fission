--@ break-after-either-test
local function kind(t)
    local ok = true
    local n = 0
    for k in pairs(t) do
        n += 1
        if type(k) ~= "number" or k < 1 then
            ok = false
            break
        end
    end
    if ok then
        return "list", n
    end
    return "map"
end
local function every(t, limit)
    local fine, at = true, 0
    while at < #t do
        at += 1
        if t[at] == nil then
            fine = false
            break
        elseif t[at] > limit then
            print("over", t[at])
            fine = false
            break
        end
    end
    return if fine then "all" else at
end
print(kind({ 1, 2 }))
print(kind({ a = 1 }))
print(kind({}))
print(kind({ [0] = 1 }))
print(every({ 1, 2, 3 }, 5), every({ 1, 9, 3 }, 5), every({}, 1))
--@ chains-in-every-place
local seen = {}
local function f(v)
    seen[#seen + 1] = tostring(v)
    return if v == 1 then nil elseif v == 2 then false else v
end
local a = { m = function(_, v) seen[#seen + 1] = "m" return v end }
local function chain(c, d, n)
    local x = c and f(n) or d and "word" or f(3)
    local y = { v = c and f(n) or d and f(2) or n > 1 and "big" or a:m(n), w = 1 }
    print(c and (f(n) and "yes" or 5) or f(4), n)
    y.z = c == 1 or n > 1 and (d and f(n) or {}) or d and f(3) or 5
    y.u = d and ((c or n > 2) and (n > 2 and `<{n}>` or "w") or f(1))
    local list = { c and (d and (n > 1 and a:m(6) or "e") or f(n)), (f(7)) }
    print(x, y.v, type(y.z) == "table" or y.z, y.u, list[1], list[2])
    return not c or d and (n > 1 and 5 or f(8)) or `{n}`
end
for _, c in { 1, false } do
    for _, d in { true, false } do
        for n = 1, 3 do
            print(chain(c, d, n), table.concat(seen, " "))
            table.clear(seen)
        end
    end
end
--@ checks-against-constants
local function expect(actual, expected, what)
    if actual ~= expected then
        print(`{what}: expected {expected}, got {actual}`)
    end
end
local at = 0
local source = { "a", "b", nil, 97, true }
local function step()
    at += 1
    return source[at]
end
expect(step(), "a", "first")
expect(step(), "c", "second")
expect(step(), nil, "third")
expect(step(), 97, "fourth")
expect(step(), false, "fifth")
expect(step(), nil, "sixth")
expect(at, 6, "count")
expect(source[1], source[2], "items")
--@ helper-arguments-in-place
local log = {}
local function note(v)
    log[#log + 1] = v
    return v
end
local base = setmetatable({}, {
    __index = function(_, k)
        note("." .. k)
        return { at = function(_, v) return k .. ":" .. tostring(v) end }
    end,
})
local place = function(from, v)
    return from.frame:at(v)
end
local function all(b)
    local kept = note(b)
    local first = { place(base, note(1)), place(base, note(b or 2)), 3 }
    local one = place(base, note(4))
    print(place(base, math.max(note(5), 1)), kept)
    local own = note(6)
    local held = place(base, note(own))
    print(first[1], first[2], one, own, held)
end
all(7)
all(nil)
print(table.concat(log, " ", 1, 4), #log)
--@ helper-text-in-lists-of-functions
local calls = {}
local function outer(get, list)
    local function rgba(c, a)
        return string.format("%s-%s", c, a)
    end
    local style = {
        "w:" .. rgba(list[1], get(list, 2)) .. ";",
    }
    local more = {
        "x",
        "y" .. rgba(get(list, 1), get(list, 3)) .. "z",
        "end",
    }
    if #style > 0 then
        local c = rgba(get(list, 2), "t")
        table.insert(style, c)
    end
    return table.concat(style, " "), table.concat(more, " ")
end
print(outer(function(t, k)
    table.insert(calls, k)
    return t[k]
end, { "a", "b", "c" }))
print(table.concat(calls, ","))
--@ helper-text-in-single-item-list
local calls = {}
local color, n, stroke = "red", 2, true
local function get(x, k)
    table.insert(calls, k)
    return x * k
end
local function rgba(c, a)
    return string.format("%s-%s", c, a)
end
local style = {
    "color:" .. rgba(color, get(n, 1)) .. ";",
}
if stroke then
    local c = rgba(get(n, 2), n)
    print(c)
end
local field = { text = "a" .. rgba(get(n, 3), color) .. "b" }
print(style[1], field.text, table.concat(calls, ","))
--@ helpers-inside-joined-text
local calls = {}
local function get(n, k)
    table.insert(calls, k)
    return n * k
end
local function rgba(c, k)
    return string.format("%s/%s", tostring(c), tostring(k))
end
local function pick(x)
    return get(x, 3)
end
local function style(a, n, stroke, w)
    local one = { "x", "k:" .. rgba(a, get(n, 1)) .. "/" .. tostring(w) }
    local two = { name = "a" .. pick(n) .. "b", size = n }
    local three = { list = { "p" .. pick(n + 1) .. "q", pick(n) .. "r" } }
    local four = "color:" .. rgba(get(n, 4), a) .. ";" .. rgba(a, get(n, 5))
    if stroke then
        local c = rgba(get(n, 2), w)
        print(c)
    end
    return one[1], one[2], two.name, two.size, three.list[1], three.list[2], four
end
print(style("red", 2, true, 7))
print(style("blue", 3, false))
print(table.concat(calls, ","))
--@ helpers-that-search
local busy = { b = true }
local function free(entry)
    for _, id in entry.ids do
        if busy[id] then
            return false
        end
    end
    return true
end
local function slot(list, key)
    for i = 0, #list - 1 do
        if list[i + 1].name == key then
            return i
        end
    end
    return -1
end
local function run(items, key)
    local out = {}
    for i, item in items do
        if item.skip or not free(item) then
            table.insert(out, "-" .. i)
        elseif free(item) and item.name ~= key then
            table.insert(out, item.name)
        end
    end
    local at
    if #items > 3 then
        at = 0
    else
        at = slot(items, key)
    end
    return table.concat(out, " "), at, slot(items, "none")
end
local items = { { name = "x", ids = { "a" } }, { name = "y", ids = { "a", "b" } }, { name = "z", ids = {}, skip = true } }
print(run(items, "y"))
print(run(items, "x"))
table.insert(items, { name = "w", ids = { "c" } })
print(run(items, "w"))
--@ lists-around-chosen-values
local seen = {}
local function wrap(f, ...)
    table.insert(seen, select("#", ...))
    return f, ...
end
local function make(name)
    table.insert(seen, name)
    return function(t)
        return name .. ":" .. tostring(t.Mode), t
    end
end
local function build(p, use)
    local list = {
        wrap(function()
            return p.Corner and "corner" or nil
        end, use),
        p.Stroke and make("s")({
            Mode = p.Mode,
            Color = wrap(function()
                return use(p.Stroke)
            end, p.Time),
        }),
        wrap(function()
            if p.Pad then
                return "pad"
            end
            return nil
        end, use),
    }
    local other = p.x or p.y
    return { a = other and "A" or "B", [use] = other and list, b = { list, p.c } }, list
end
local function id(x)
    return x
end
for _, p in { { Corner = 1, Stroke = 2, Mode = "m", Pad = 3, y = 1, c = 4 }, { Mode = "n" } } do
    local out, list = build(p, id)
    print(out.a, #out.b, out.b[1] == list, #list, type(list[1]), list[2], type(list[3]), list[4] == id, out[id] == list)
    print(list[1](), list[3]())
end
print(table.concat(seen, ","))
--@ lists-of-calls-with-choices
local kit = {}
for _, name in { "row", "icon", "label", "toggle", "button" } do
    kit[name] = function(...)
        local parts = {}
        for i = 1, select("#", ...) do
            local v = select(i, ...)
            if type(v) == "table" then
                local keys = {}
                for k, x in v do
                    keys[#keys + 1] = tostring(k) .. "=" .. (if type(x) == "function" then "fn" else tostring(x))
                end
                table.sort(keys)
                v = table.concat(keys, ",")
            end
            parts[i] = tostring(v)
        end
        return name .. "(" .. table.concat(parts, ";") .. ")"
    end
end
local function tr(id, extra)
    return "tr:" .. id .. (extra and extra.n or "")
end
local function build(on, late, title, fans)
    local head = {
        kit.row({ gap = 8 }, {
            kit.icon({ name = on and "play" or "check", color = on and "a" or late and "b" or "c", size = 18 }),
            kit.label({ text = title or tr("untitled"), size = 16 }),
        }),
        kit.label({ text = "* " .. tr("due"), color = late and "red" or "grey" }),
    }
    table.insert(head, kit.button({ kind = "p", text = late and tr("save") or tr("add") }))
    local body = {
        kit.label({ text = late and tr("edit") or tr("new"), w = 1 }),
        kit.row({ gap = 1 }, {
            kit.toggle({ on = on, enabled = not late and tr("x") == "tr:x", change = function() return on end }),
            kit.label({ text = 1 }),
        }),
    }
    if on then
        print(#body, body[1])
    else
        for i, fan in ipairs(fans or {}) do
            local n = fan.index or i - 1
            table.insert(body, kit.label({ text = tr("fan", { n = tostring(n + 1) }), n = n }))
        end
    end
    print(table.concat(head, "|"))
    print(table.concat(body, "|"))
end
build(true, false, nil, nil)
build(false, true, "t", { { index = 4 }, {} })
build(false, false, nil, { {} })
--@ lists-of-tables-with-functions
local calls = {}
local ui = setmetatable({}, {
    __index = function(_, kind)
        table.insert(calls, kind)
        return function(props)
            return { kind = kind, props = props }, kind
        end
    end,
})
local function send(x)
    table.insert(calls, "send " .. x)
end
local function tr(x)
    table.insert(calls, "tr " .. x)
    return "<" .. x .. ">"
end
local function panel(player)
    local rows = {
        ui.button({
            glyph = "prev",
            enabled = player.prev ~= false,
            onClick = function()
                send("previous")
            end,
        }),
        ui.button({
            glyph = player.on and "pause" or "play",
            tip = player.on and tr("pause") or tr("play"),
            onClick = function()
                send("toggle")
            end,
        }),
        ui.button({
            glyph = "next",
            enabled = player.next ~= false,
            onClick = function()
                send("next")
            end,
        }),
    }
    return ui.row({ gap = 4 }), rows
end
local row, rows = panel({ on = true, prev = false })
print(row.kind, #rows, rows[4])
for _, r in { rows[1], rows[2], rows[3] } do
    r.props.onClick()
    print(r.kind, r.props.glyph, r.props.tip, r.props.enabled)
end
print(table.concat(calls, "|"))
--@ lists-with-inlined-operands
local order = {}
local function read(b, at)
    table.insert(order, at)
    return b[at] or 0
end
local function vec(b, p)
    return read(b, p) + read(b, p + 4) * 10 + read(b, p + 8) * 100
end
local function load(b, at, n)
    local head = { width = read(b, at), height = read(b, at + 4) }
    head.box = {
        bounds = { [0] = vec(b, at + 20), vec(b, at + 32) },
        count = n,
    }
    return head
end
local data = {}
for i = 1, 60 do
    data[i] = i % 7
end
local head = load(data, 1, 9)
print(head.width, head.height, head.box.bounds[0], head.box.bounds[1], head.box.count)
print(table.concat(order, " "))
local stamp = 0
local function tick(x)
    stamp += x
    return stamp
end
local function twice(x)
    return tick(x) * 2 + tick(x)
end
-- the first item must be read ahead of what the second does
local list = { stamp, twice(stamp + 1), stamp, { stamp, twice(2) } }
print(list[1], list[2], list[3], list[4][1], list[4][2], stamp)
--@ loops-that-end-by-leaving
local log = {}
local function note(...)
    table.insert(log, table.concat({ ... }, " "))
end
local function first(t, bad)
    for i, v in t do
        note("see", i)
        if v == bad or i > 3 then
            note("stop", v)
            break
        end
    end
end
local function kept(t)
    for i = 1, #t do
        if t[i] == 0 or t[i] == "" then
            continue
        end
        note("keep", t[i])
        break
    end
end
local function both(t)
    local n = 0
    repeat
        n += 1
        local v = t[n]
        if v and v > 2 then
            note("big", v)
            break
        end
    until n > #t
    return n
end
first({ 1, 2, 3, 4, 5 }, 2)
first({ 1, 2, 3, 4, 5 }, 9)
kept({ 0, "", 7, 8 })
kept({ 0 })
note(both({ 1, 2, 3, 4 }), both({ 1 }))
print(table.concat(log, ";"))
