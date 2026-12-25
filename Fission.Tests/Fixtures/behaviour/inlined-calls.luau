--@ arms
local function damage(base, mitigation)
	if base > 20 then
		return base - mitigation
	end
	return base * 2 - mitigation
end
local W = {}
function W.a(base) return damage(base, 4) + 1 end
function W.b(kind, base)
	local dealt
	if kind == "storm" then
		dealt = damage(base, 4)
	else
		dealt = damage(base, 1)
	end
	return dealt + 1
end
function W.c(base) local d = damage(base, 4); return d + 1 end
function W.d(base, m) return damage(base, m) + 1 end
function W.e(a, b) return damage(a, 1) + damage(b, 4) end
for _, v in { 3, 25 } do
    print(W.a(v), W.b("storm", v), W.b("hail", v), W.c(v), W.d(v, 7), W.e(v, v))
end
local function pick(kind, base)
    local got
    if kind == 1 then
        got = damage(base, 2)
    elseif kind == 2 then
        got = damage(base, 9)
    else
        got = base
    end
    return got
end
print(pick(1, 30), pick(2, 30), pick(3, 30), pick(1, 3), pick(2, 3))
local function fee(k, p)
    if p > 5 then
        return k * 2 + p
    end
    return k + p
end
local function quote(x)
    local r = x.a and fee(x.k, 2) or fee(x.p, x.k)
    if r > x.c then
        return x.c
    end
    return r
end
print(quote({ a = true, k = 3, p = 1, c = 100 }), quote({ a = false, k = 9, p = 1, c = 100 }), quote({ a = false, k = 3, p = 1, c = 2 }))
--@ calls2
local T = { a = 0, b = 1, c = 2 }
local function tierOf(role)
	return T[role] or 0
end
local function window(rating, spread)
	if rating > spread then
		return spread
	end
	return rating * 2 + spread
end
local function yieldOf(plots, rain)
	return plots * 2 + rain
end
local function feeFor(km, parcel)
	if parcel > 5 then
		return km * 2 + parcel
	end
	return km + parcel
end
local W = {}
function W.f(p, q, r) return p and tierOf(q) * #r or tierOf(r) * #q end
function W.slots(pool, rating)
	local picked = {}
	for slot = 1, window(#pool, rating) do
		picked[slot] = pool[slot] or slot
	end
	return table.concat(picked, ",")
end
function W.steps(a, b)
	local n = 0
	for i = 1, yieldOf(a, b), yieldOf(1, 1) do
		n += i
	end
	for i = yieldOf(a, 1), yieldOf(3, b) do
		n = n * 2 + i
	end
	for i = 10, 1, yieldOf(-1, -1) do
		n -= i
	end
	return n
end
function W.a(plots, rain) return yieldOf(plots, 1) * 3 + yieldOf(rain, 2) - yieldOf(4, plots) end
function W.b(plots, rain) return yieldOf(rain, plots) + yieldOf(2, rain) * yieldOf(plots, 7) end
function W.c(plots) return yieldOf(plots, 5) - yieldOf(plots, 6) end
function W.d(o) return feeFor(o.km, 2) + feeFor(o.a, 9) end
function W.e(o)
	local fee = o.a > 1 and feeFor(o.km, 2) or feeFor(o.a, o.km)
	if fee > o.cap then
		return o.cap
	end
	return fee
end
function W.h(o) return feeFor(2, o.km) - feeFor(o.a, 5) * feeFor(o.km, 6) end
for _, q in { "a", "b", "c", "zz" } do
	print(W.f(true, q, "b"), W.f(false, "c", q), W.f(q == "b", q, "c"))
end
print(W.slots({ 5, 6, 7 }, 2), W.slots({ 5, 6 }, 4))
print(W.steps(1, 2), W.steps(3, 4), W.steps(0, 0))
for i = 1, 4 do
	print(W.a(i, i * i), W.b(i, 7 - i), W.c(i))
	local o = { km = i * 3, a = i, cap = 9 }
	print(W.d(o), W.e(o), W.h(o))
end
--@ closures
local function pressCost(stock, slot)
	local base = stock[slot] or 0
	return base * 2 + slot
end
local function barWidth(value, scale)
	if value > scale * 10 then
		return scale * 10
	end
	return value * scale
end
local W = {}
function W.bind(stock)
	local handlers = {}
	for slot = 2, 1, -1 do
		handlers[#handlers + 1] = function(qty)
			return pressCost(stock, slot) * qty
		end
	end
	return handlers
end
function W.lanes(total)
	local lanes = {}
	for i = 1, 2 do
		lanes[i] = function()
			return barWidth(total + i, 3), barWidth(total, i)
		end
	end
	return lanes
end
function W.many(stock)
	local out = {}
	for slot = 1, 9 do
		out[slot] = function(qty)
			slot += qty
			return slot * stock[1]
		end
	end
	for key, value in stock do
		out[#out + 1] = function() return key * value end
	end
	return out
end
function W.nested(n)
	local out = {}
	for i = 1, 2 do
		for j = 3, 4 do
			out[#out + 1] = function() return function() return i * 10 + j + n end end
		end
	end
	return out
end
function W.same()
	local t = {}
	t[1] = function() return 1 end t[2] = function() return 2 end
	for i = 1, 2 do t[i + 2] = function(x) local y = x * i return function() y += i return y end end end
	return t
end
local b = W.bind({ 7, 9 })
print(#b, b[1](2), b[2](3))
local l = W.lanes(8)
print(l[1](), l[2]())
local m = W.many({ 4, 5 })
print(#m, m[1](1), m[1](1), m[9](2), m[10](), m[11]())
for _, f in W.nested(100) do print(f()()) end
local s = W.same()
print(s[1](), s[2](), s[3](5)(), s[4](5)())
local again = s[4](1)
print(again(), again())
--@ closurevars
local base = setmetatable({}, {
    __sub = function(a, b) return type(a) .. type(b) end,
    __index = function(_, k) return "ix" .. tostring(k) end,
    __call = function(_, x) return x end,
})
local function run(flag, seed)
    local v1 = function(p1)
        return p1
    end
    if flag then
        v1 = base - v1
    else
        v1 = seed or v1
    end
    return type(v1), v1
end
local step = function(p)
    return p
end
if select("#", ...) == 0 then
    step = step and base
else
    step = step or 591
end
print(step[319], step(4))
local wrap = function(f)
    return base
end
for i = 1, 3 do
    wrap = wrap(i) and wrap
end
print(type(wrap), wrap(2) == base)
local other = function(p)
    return base
end
other = other(1)
print(other[2])
print((run(true)), (run(false)), (run(false, 3)))
local acc = function() return 1 end
while acc do
    acc = acc() == 1 and function() return 2 end or nil
end
print(acc)
--@ earlyexit
local function full(b)
    for i = 1, 9 do
        if b[i] == "" then
            return false
        end
    end
    return true
end
local function find(b, w)
    for i = 1, 4 do
        if b[i] == w and w then
            return i
        end
    end
end
local function hand(b)
    if b[1] == "" or b[2] == "" or b[3] == "" then
        return false
    end
    return true
end
local function allset(b)
    for i = 1, 4 do
        if not b[i] then return false end
    end
    return true
end
local g = { 1, 2, 3, 4, 5, 6, 7, 8, 9 }
print(full(g), full({}), find(g, 3), hand(g), allset(g), allset({ 1, 2 }))
local function any(b, n)
    for i = 0, 3 do
        if b[i + 1] == n then
            print("hit", i)
            return i * 2
        end
        if b[i + 1] == "stop" then
            return -1
        end
    end
    return nil
end
local function skipwalk(b)
    local total = 0
    for i = 1, 5 do
        if not b[i] then
            continue
        end
        if b[i] == "end" then
            break
        end
        total += b[i]
    end
    return total
end
print(any(g, 3), any({ 7, "stop" }, 1), any({}, 1), skipwalk(g), skipwalk({ 1, false, 3, "end", 9 }))
--@ implied
local log = {}
local function note(...) log[#log + 1] = table.concat({ ... }, " ") end
local function level(v, reserve)
	local label = "ok"
	if v > 80 then
		if v > 25 then
			label = "full"
		else
			label = "never"
		end
	elseif v < reserve then
		label = "critical"
	end
	return label
end
local function access(v)
	if v > 10 then
		return "admin"
	end
	if v > 20 then
		return "root"
	end
	if v ~= v then
		return "nan"
	end
	if v <= 10 then
		return "guest"
	end
	return "other"
end
local function zones(d)
	local out = ""
	if d < 10 then
		out = out .. "near"
	end
	if not (d < 10) then
		out = out .. "far"
	end
	if d >= 10 then
		out = out .. "!"
	end
	return out
end
local function drain(n, rate)
	local head, taken = 0, 0
	while head < n do
		head = head + 1
		taken = taken + head * rate
		if not (head < n) then
			break
		end
	end
	return taken, head
end
local function tries(limit, f)
	local count = 0
	while count < limit do
		count += 1
		if f(count) then
			return "ok", count
		end
		if count >= limit then
			break
		end
	end
	return "gave up", count
end
local function seats(list)
	local a, b = 0, 0
	for _, seat in list do
		if seat == 2 then
			a += 1
		end
		if seat ~= 2 then
			b += 1
		end
	end
	return a, b
end
local function codec(value)
	if value == nil then
		return "never"
	end
	note("got")
	if value ~= nil then
		return "v" .. tostring(value)
	end
	return "dead"
end
local function moved(x)
	if x > 5 then
		x = x - 10
	end
	if x > 5 then
		return "big"
	end
	if x <= 5 then
		return "small"
	end
	return "neither"
end
local function captured(x)
	local function bump() x += 100 end
	if x < 5 then
		bump()
		if x < 5 then
			return "low"
		end
		return "bumped"
	end
	return "high"
end
local function counter()
	local out = {}
	for i = 3, 9 do
		if i < 3 then
			out[#out + 1] = "below"
		end
		if i > 9 or i == 5 then
			out[#out + 1] = "five"
		end
	end
	for i = 9, 3, -2 do
		if i <= 9 then
			out[#out + 1] = i
		end
	end
	return table.concat(out, ",")
end
local Point = {}
Point.__index = Point
Point.__lt = function(a, b)
	note("lt")
	return a.v < b.v
end
local function points(a, b)
	if a < b then
		note("first")
	end
	if not (a < b) then
		note("second")
	end
	if a < b then
		return "less"
	end
	return "not less"
end
local function flags(c, d)
	local found = false
	if c then
		found = true
	else
		found = d
	end
	if found then
		return "found"
	end
	return "lost"
end
local nan = 0 / 0
for _, v in { 90, 80, 25, 5, -1, nan, 10, 20, 11, 5.5, 1 / 0 } do
	print(v ~= v and "nan" or v, level(v, 10), access(v), zones(v), moved(v), captured(v))
end
print(drain(4, 2), drain(0, 1), drain(2.5, 1))
print(tries(3, function(n) return n == 5 end), tries(3, function(n) return n == 2 end), tries(0, print))
print(seats({ 1, 2, 3, 2, "2", 2.0 }))
print(codec(nil), codec(5), codec(false))
print(counter())
print(points(setmetatable({ v = 1 }, Point), setmetatable({ v = 2 }, Point)), points(3, 2), points("a", "b"))
print(flags(true, false), flags(false, true), flags(false, nil))
print((pcall(level, "x", 1)), (pcall(zones, {})))
print(table.concat(log, ";"))
local function plan(v)
	local route = { "north", "central", "harbor" }
	local open = { 1, 2 }
	local out = {}
	for i = 1, #route do
		out[i] = route[i] .. v * i
	end
	open[3] = v
	if #route ~= 3 then
		return "short"
	end
	if #open == 2 then
		return "closed"
	end
	return table.concat(out, ",")
end
print(plan(2))
--@ lists
local function plan(weight)
    local legs = { "north", "central", "harbor" }
    local route = legs
    local stops = {}
    for index = 1, #route do
        stops[index] = route[index] .. weight * index
    end
    if #route ~= 3 then
        print("dead length")
        return {}
    end
    return stops
end
local function grown(extra)
    local legs = { "a", "b", "c" }
    local route = legs
    legs[#legs + 1] = extra
    if #route ~= 3 then
        return "grew " .. #route
    end
    return "same"
end
local function handed(extra)
    local legs = { "a", "b", "c" }
    local route = legs
    local seen = route
    table.insert(seen, extra)
    if #legs ~= 3 then
        return "handed " .. #legs
    end
    return "same"
end
local function flags(n, m)
    local ok = true
    if n < 0 then
        ok = false
    end
    local found = false
    if n == m then
        found = true
    end
    local either = false
    if n > m then
        either = n
    end
    return ok, found, either
end
print(table.concat(plan(2), ","), grown("d"), handed("d"), grown(nil), handed(nil))
print(flags(1, 2)) print(flags(-1, -1)) print(flags(0 / 0, 1)) print(flags(3, 2))
--@ loops
local function digits(n)
	local total = 0
	while n > 0 do
		total += n % 10
		n = n // 10
	end
	return total
end
local function upto(n)
	local total = 0
	local i = 0
	while i < n do
		total += i % 10
		i = i + 1
	end
	return total
end
local function sum(n)
	local total = 0
	for i = 1, n do
		total += i % 10
	end
	return total
end
local W = {}
function W.a(x) return digits(x) end
function W.b(x) return upto(x) end
function W.c(x) return sum(x) end
function W.d(x) return digits(x) * 7 end
function W.e(x) return upto(x) * 7 end
function W.f(x) return sum(x) * 7 end
function W.g(x) local k = digits(x); return k end
for _, v in { 0, 7, 128 } do print(W.a(v), W.b(v), W.c(v), W.d(v), W.e(v), W.f(v), W.g(v)) end
--@ obfuscated
local seed = tonumber("7")
local function noisy(items, n)
    local s, h, a, b, t = 17, n, 0, nil, nil
    while s ~= 0 do
        if s == 17 then
            a = 4
            b = a
            t = { 1, 2 }
            t.k = 9
            s = n > 3 and 23 or 31
        elseif s == 23 then
            a = 0
            while true do
                b = 0
                t = { b }
                t[1] = 5
                if not (a < 3) then break end
                h = (h * 31 + items[a + 1]) % 1009
                b = h
                h = h + b
                a += 1
            end
            t = items
            t.seen = h
            s = 44
        elseif s == 31 then
            t = {}
            items.other = t
            t[1] = n
            t = { 2 }
            t[1] = 8
            s = 44
        elseif s == 44 then
            b = h
            a = b + 1
            h = a * 2
            local keep = t
            keep[2] = 6
            s = 58
        elseif s == 58 then
            for i = 1, 2 do
                a = i
                b = a * 2
                h = h + (i == 2 and b or 0)
            end
            s = 0
        end
    end
    return h
end
local one, two = { 3, 1, 4 }, { 1, 5, 9 }
print(noisy(one, seed), one.seen, one[2], one.other)
print(noisy(two, 2), two.seen, two[2], two.other and two.other[1])
local meta = setmetatable({}, { __newindex = function(t, k, v) print("set", k, v) rawset(t, k, v) end, __add = function(l, r) print("add") return 1 end })
local function kept(x, n)
    local s, a, t = 5, nil, nil
    while s ~= 0 do
        if s == 5 then
            a = x + 1
            a = 0
            t = x
            t.first = n
            s = n > 0 and 6 or 7
        elseif s == 6 then
            t = nil
            a = x.first
            s = 8
        elseif s == 7 then
            a = 2
            s = 8
        elseif s == 8 then
            s = 0
        end
    end
    return a
end
print(kept(meta, 1), kept(meta, 0), rawget(meta, "first"))
local function raises(fn, n)
    local s, a, b = 5, nil, 0
    while s ~= 0 do
        if s == 5 then
            a = -(if fn.x then 28 else 35.5)
            a = 1
            s = 6
        elseif s == 6 then
            b += (fn.y and 3 or 4)
            b = n
            s = 7
        elseif s == 7 then
            a = #fn
            a = 2
            s = 0
        end
    end
    return a + b
end
print((pcall(raises, print, 1)))
print(pcall(raises, setmetatable({}, { __index = function(_, k) print("get", k) end, __len = function() print("len") return 0 end }), 4))
--@ onevalue
local n = tonumber("7")
local function walk(b)
    local total = 0
    for i = 1, 5 do
        if b[i] == "end" then
            break
        end
        total += b[i]
    end
    return total
end
local function part(x)
    if x > 3 then
        return x
    end
end
local function two(x)
    if x > 3 then
        return x, x + 1
    end
    return x
end
local function through(x)
    return walk({ x, x, x, x, x })
end
local function spread(x)
    return two(x)
end
print(walk({ 1, n, 3, "end", 9 }))
print((part(n)), (part(1)))
print((two(n)))
print(two(n))
print((two(1)))
print((through(2)))
print((spread(5)))
print(select("#", (part(1))), select("#", part(1)))
local walked = walk
walked = part
print((walked(1)))
--@ rank
local function digits(n)
    local total = 0
    while n > 0 do
        total += n % 10
        n = n // 10
    end
    return total
end
local function rank(card, wild)
    if card == wild then
        return 15
    end
    return card * 3 - 2
end
local function weigh(lap, bias)
    return lap * 3 - bias
end
local function sums(x)
    return digits(x) + digits(x + 11)
end
local function tied(a, b)
    if rank(a, 3) == rank(b, 3) then
        return "tie"
    end
    return "clear"
end
local function front(a, b)
    if weigh(a, 2) <= weigh(b, 2) then
        return "first"
    end
    return "second"
end
local function total(first, second)
	return rank(first, 1) + rank(second, 6)
end
print(sums(19), sums(904), tied(3, 3), tied(3, 4), tied(5, 5), front(1, 2), front(2, 1), total(1, 2))
--@ tables
local seed = tonumber("3")
local function junk(x, n)
    local a, b, c = 0, 0, 1
    local h = x
    repeat
        b = a
        c = {}
        for i = 1, 2 do
            c[i] = 92 - i * 21
        end
        c = 33
        a = b + 109
        h = h * 3 + n
    until not (h < 500)
    local k = 0
    while k < 3 do
        if h < a then
            h = h + 46
        end
        k = k + 1
        b = { 51, 28, 33 }
        local s = 0
        c = 1
        for i = 1, #b do
            c = 1
            s += b[i]
        end
        b = 0
    end
    return h, a
end
local function aliased(flag)
    local a = { 1, 2, 3 }
    local b = a
    for i = 1, 3 do
        b[i] = i * 10
    end
    local c = { 1, 2 }
    local d = flag and c or a
    d[1] = 99
    for i = 1, 2 do
        d[2] = i
    end
    b = nil
    return table.concat(a, ","), table.concat(c, ",")
end
local function handed()
    local t = { 1, 2 }
    local sink = {}
    sink[1] = t
    for i = 1, 2 do
        t[i] = i + 5
    end
    local u = { 4 }
    local get = function() return u end
    for i = 1, 3 do
        u[i] = i * i
    end
    local v = { 7 }
    local w = v
    if #sink == 1 then
        w = { 8 }
    end
    for i = 1, 2 do
        w[1] = i
    end
    return sink[1][1] + sink[1][2], #get(), v[1], w[1]
end
local function swapped()
    local p, q = { 1 }, { 2 }
    p, q = q, p
    for i = 1, 2 do
        p[1] = i + 40
    end
    local r, s = p, p
    r[1] = 77
    return p[1], q[1], s[1]
end
print(junk(seed, 4)) print(junk(9, 1))
print(aliased(true)) print(aliased(false))
print(handed()) print(swapped())
--@ code-that-only-resembles-a-helper
local items, out = {}, { n = 0 }
local function add(id, name, extra)
    local entry = { id = id, name = name }
    if extra then
        entry.extra = extra
    end
    items[id] = entry
end
local function say(text, loud)
    if loud then
        out.n += 100
    end
    print(out.n, text)
end
local function main(a)
    add(1, a.x, a.y)
    items[2] = { id = 3, name = a.x }
    items[4] = { name = a.y, id = 4, other = true }
    say(a.x, a.y)
    out.n += 100
    print(out.n, a.y)
    print(out.n + 1, a.x)
end
main({ x = "x", y = "y" })
main({ x = "z" })
for id, entry in items do
    print(id, entry.id, entry.name, entry.extra, entry.other)
end
--@ helpers-also-passed-on
local seen = {}
local function watch(item)
    if not item.live then
        return
    end
    table.insert(seen, item.name)
    item.on(function()
        table.insert(seen, item.name .. "!")
    end)
end
local function each(list, f)
    for _, item in list do
        f(item)
    end
end
local function start(items)
    each(items, watch)
    for _, item in items do
        watch(item)
    end
end
local function item(name, live)
    return { name = name, live = live, on = function(f)
        f()
    end }
end
start({ item("a", true), item("b", false), item("c", true) })
print(table.concat(seen, " "))
local function reset(list)
    if #list > 3 then
        table.clear(list)
        print("cleared")
    end
    if list.extra then
        list.extra = nil
        print("no extra")
    end
end
each({ seen }, reset)
local function own(list)
    if #list > 3 then
        table.clear(list)
        print("cleared")
    end
    print("mine", #list)
end
own({ 1, 2, 3, 4 })
--@ helpers-given-constants
local items = {}
local function add(id, name, extra)
    local entry = { id = id, name = name, seen = false }
    if extra then
        for key, value in extra do
            entry[key] = value
        end
    end
    items[id] = entry
end
local function extras(n)
    return { price = n, tag = "t" .. n }
end
local function show()
    local ids = {}
    for id in items do
        table.insert(ids, id)
    end
    table.sort(ids, function(a, b)
        return tostring(a) < tostring(b)
    end)
    for _, id in ids do
        local entry = items[id]
        print(id, entry.id, entry.name, entry.seen, entry.price, entry.tag)
    end
end
add(1, "one")
add(2, "two", extras(3))
add("k", tostring(5), nil)
add(4, "four", extras(6))
show()
--@ helpers-that-leave-early-called-last
local busy, count = false, 0
local function ask(who)
    if busy or who.id == 0 then
        return
    end
    busy = true
    count += 1
    print("asked", who.id, count)
end
local function first(who, ready)
    print("first", who.id)
    if ready then
        ask(who)
    end
end
local function second(who)
    print("second", who.id)
    ask(who)
end
local function third(who, ready)
    if ready then
        ask(who)
    else
        print("not ready", who.id)
    end
end
local function pick(list, key)
    for _, item in list do
        if item.key == key then
            return item.value
        end
    end
    return "none"
end
local function chosen(list, key)
    print("choosing")
    return pick(list, key)
end
first({ id = 1 }, false)
first({ id = 0 }, true)
first({ id = 2 }, true)
second({ id = 3 })
busy = false
second({ id = 4 })
busy = false
third({ id = 5 }, true)
third({ id = 6 }, true)
third({ id = 7 }, false)
print(chosen({ { key = 1, value = "a" }, { key = 2, value = "b" } }, 2), chosen({}, 1))
--@ helpers-that-use-helpers
local made = {}
local colors = { red = 1, blue = 2 }
local function make(class, name, parent)
    local child = { class = class }
    child.name = name
    child.parent = parent and parent.name
    table.insert(made, child)
    return child
end
local function block(parent, name, size, color, class, solid)
    local part = make(class or "part", name, parent)
    part.size = size
    part.color = colors[color]
    part.solid = solid == true
    part.fixed = solid ~= false
    return part
end
local function build(root, sizes)
    local a = block(root, "a", sizes.a, "red")
    local b = block(root, "b", sizes.b, "blue", "wedge")
    block(a, "c", sizes.c, "red", nil, true)
    block(b, "d", sizes.d, sizes.color, sizes.class, sizes.solid)
    return b
end
print(build({ name = "root" }, { a = 1, b = 2, c = 3, d = 4, color = "blue", class = "ball", solid = false }).name)
for _, part in made do
    print(part.class, part.name, part.parent, part.size, part.color, part.solid, part.fixed)
end
--@ helpers-with-default-arguments
local log, fallback = {}, { name = "fallback" }
local function attach(name, parent)
    local ok, value = pcall(string.rep, name, 2)
    if ok and value then
        local owner = parent or fallback
        owner[#owner + 1] = value
        table.insert(log, owner.name .. ":" .. value)
    else
        table.insert(log, "failed " .. tostring(name))
    end
end
local function run(other)
    attach("a")
    attach("b", other)
    attach(nil, other)
    attach("c")
end
run({ name = "given" })
print(table.concat(log, " "), #fallback)
--@ helpers-with-flags
local out = { n = 0 }
local function say(text, loud, times)
    if loud then
        out.n += 100
    end
    if times > 2 then
        print("many", text, times)
    else
        print("few", text)
    end
    out.n += times
end
local function kind(value, how)
    if how == "error" then
        out.last = value
        print("error", value)
    elseif how == "note" then
        print("note", value)
    else
        print("other", how, value)
    end
    out.n += 1
end
local function main(a, b)
    say(a.x, true, 1)
    say(a.y, false, 5)
    say(a.z, b, 2)
    say(a.x, b, a.n)
    kind(a.x, "error")
    kind(a.y, "note")
    kind(a.z, a.y)
    kind(a.z)
end
main({ x = "x", y = "y", z = "z", n = 3 }, nil)
main({ x = 1, y = 2, z = 3, n = 1 }, true)
print(out.n, out.last)
--@ lists-that-name-later-values
local function row(kind, props, children)
    return { kind = kind, props = props, children = if children and #children > 0 then children else nil }
end
local function view(folded, extra)
    local list = {
        row("row", { row("icon", { key = "a", name = if folded then "x" else "y" }) }),
        row("row", { key = "space" }, {}),
        row("row", { key = extra }, { extra }),
    }
    return list
end
local function show(value, depth)
    if type(value) ~= "table" then
        return tostring(value)
    end
    local keys, parts = {}, {}
    for key in value do
        table.insert(keys, tostring(key))
    end
    table.sort(keys)
    for _, key in keys do
        table.insert(parts, key .. "=" .. show(value[tonumber(key) or key], depth + 1))
    end
    return "{" .. table.concat(parts, ",") .. "}"
end
print(show(view(true, "e"), 0))
print(show(view(false, 4), 0))
--@ a call leaves out the parameter only code after a sure return reads
factor = 3
local function first(w)
    for i = 1, 2 do
        if not 8 ~= 8 then return i + i * factor end
    end
    return w * 2
end
print("h", first())
print("h", first(4))
--@ a call leaves out a parameter that is stepped after a sure return
local function pick(list, at)
    for i = 1, 3 do
        if i > 0 then return list[i] end
        at += i
    end
    return at
end
print(pick({ 7 }), pick({ 8, 9 }, 5), pick({}, nil))
--@ both results of a call are passed on after its first one was tested
local unit = { mul = 3 }
local function fold(xs, start)
    local v = start
    local used = 0
    for i = 1, #xs do
        used = used + 1
        v = v * unit.mul + xs[i]
        if v > 50 then break end
    end
    return v, used
end
local function show(xs, s)
    local a, ua = fold(xs, s)
    if a > 1000 then
        print("big", a, ua)
    elseif fold(xs, 0) % 2 == 0 and ua ~= 0 then
        print("even", fold(xs, 0))
    elseif fold(xs, s) == fold(xs, s) then
        print("same", a)
    end
end
show({ 1, 2, 3 }, 0)
show({ 9, 9 }, 1)
show({}, 2)
--@ a function handed to an inlined call ends up in the table it stores
local tasks = {}
local function spawn(name, body)
    local co = coroutine.create(body)
    table.insert(tasks, { name = name, co = co, done = false })
end
spawn("a", function(tick)
    print("in", tick)
    return "done"
end)
spawn("b", function() return 1, 2 end)
for _, t in ipairs(tasks) do
    print(t.name, t.done, coroutine.resume(t.co, 5))
end
--@ items side by side in a list come from calls giving two results
local function pair(a, b) return a, b end
local function three() return 1, 2, 3 end
local t = { pair(1, 2), pair(3, 4), three() }
print(#t, t[1], t[2], t[3], t[4], t[5], t[6])
print(pair(5, 6), pair(7, 8))
--@ an inlined function's local shares its name with the caller's
local function rate(from) return nil, "no row " .. from end
local function convert(amount, from)
    local r, err = rate(from)
    if r == nil then return nil, err end
    local out = amount * r
end
for i, job in ipairs({ { 9, "x" } }) do
    local out, err = convert(job[1], job[2])
    print(i, "error", err)
end
local stock = { { key = "clip", left = 100 } }
local function find(key)
    for i, item in ipairs(stock) do return item, i end
end
local function restock(key, n)
    local item = find(key)
    return true, item.left
end
print(select(2, restock("pad", 1)))
--@ a captured value shares its name with an inlined function's local
local lines = {}
local function retry(attempts, fn)
    for i = 1, attempts do
        local res, err = fn(i)
        if res then return res, i end
    end
end
local function process(job)
    local res, tries = retry(3, function(attempt)
        lines[#lines + 1] = job.ref .. attempt
        return { got = job.amount }, nil
    end)
    print(res.got .. " after " .. tries)
end
process({ ref = "p", amount = 61 })
print(#lines)
local function make(n, acc)
    local read = function() return n % 251 end
    print("made", read())
    return 1
end
from = 3
print(make(from % 4, make(1, 2)))
--@ a local hides a library function only inside its block
local function run(n)
    local out = {}
    for i = 1, n do
        do
            local type
            if i % 2 == 0 then type = function(x) return "e" .. x end end
            out[#out + 1] = type and type(i) or "-"
        end
        out[#out + 1] = type(i)
    end
    return table.concat(out, ",")
end
print(run(4))
--@ a plain constant is no call of a function that would give it
local function bump(v) return v + 1 end
local calls = 0
local hook = function(v) return v + 1 end
local function run(p)
    bump(p)
    for v = 1, 3 do hook(v) end
    p = 1
    calls += p
    return p * 3
end
for i = 1, 3 do
    if i == 2 then
        hook = function(v)
            calls = calls + v
            return v * 2
        end
    end
    print(run(i), calls)
end
--@ all results of a call go on beside a body put in place of another
local log = {}
local function both(v)
    return v + 2, v * 2
end
local function show(...)
    log[#log + 1] = table.concat({ ... }, " ")
end
local function run(p, q)
    local cells = { 10, 20, 30 }
    local count = 0
    local a, b, c, d = p, q, 3, 4
    p = math.max(select(2, both(a)) + 1, b)
    for k = 1, 3 do
        local first, second = count, both(k)
        cells[1], c = math.max(both(b), count), k
    end
    show(p, a, b, c, d, cells[1])
end
run(7, 1)
run(-3, 9)
local waits = coroutine.wrap(function(from)
    show("s", both(from % 101))
    local n = 0
    while n < 2 do
        n = n + 1
        from = n
    end
    local first, second = both(from)
    return first
end)
show(waits(5))
print(table.concat(log, ", "))
--@ one body after another leaves its value in a register the next takes
local function make(...)
    return { ... }
end
local function second(t)
    local r = t[2]
    if r then
        r = r .. "b"
    end
    local q = r
    return q or "nil"
end
print(second({ "x", "y" }), second({}), second({ 1, 2 }))
print(second(make("x", "y")), second(make()), second(make(1, 2)))
local function larger(t)
    local r = t[1]
    if t[2] then
        r = t[2]
    end
    return -r
end
print(larger({ 1, 2 }), larger({ 3 }), larger(make(4, 5)))
--@ a captured variable takes the register of a body's own local
local function mul(x)
    local p = 1
    p = p * x
    return p
end
local shared = mul(2)
local both = function()
    return shared + mul(1)
end
shared = mul(3)
print(both(), shared)
local function sum(n)
    local acc = 0
    for i = 1, 3 do
        acc = acc + n
    end
    return acc
end
local function outer(x)
    local a = sum(x)
    local f = function(y)
        return sum(y) + a
    end
    a = sum(x + 1)
    return f(1), f(a)
end
print(outer(1))
print(outer(2))
--@ copies of a body share the closure each keeps in a variable of its own
local saved = {}
local function show(...) saved[#saved + 1] = table.concat({ ... }, " ") end
local function byRef(x)
    local cb = function() return 1 end
    saved[#saved + 1] = function() return cb and cb() or x end
    saved[#saved + 1] = function() cb = nil end
end
byRef("a")
byRef("b")
local function byValue(x)
    local cb = function() return 2 end
    saved[#saved + 1] = function() return cb and x end
end
byValue("c")
byValue("d")
local function merged(x)
    local cb = function() return 3 end
    if saved[x] then cb = nil end
    show("m", tostring(cb and cb()))
end
merged(1)
merged(100)
local function cleared()
    local cb = function() return 4 end
    local clear = function() cb = nil end
    clear()
    show("c", tostring(cb))
end
cleared()
cleared()
local function late(x)
    local cb
    if x then cb = function() return 5 end end
    saved[#saved + 1] = function() return cb and cb() or "none" end
end
late(true)
late(saved.x)
late(saved[1])
for round = 1, 2 do
    for i, s in ipairs(saved) do print(round, i, type(s) == "function" and s() or s) end
end
--@ a shared closure stored under a test, returned, and cleared by another closure
local function make(flag)
    local v
    if flag then
        v = function() return "x" end
    end
    return function() return v and v() or "none" end, function() v = nil end
end
local get, clear = make(true)
local other = make(1 == 1)
local none = make(nil)
print(get(), other(), none())
clear()
print(get(), other(), none())
for i = 1, 3 do
    local read, drop = make(i ~= 2)
    print(i, read())
    drop()
    print(i, read())
end
