--@ a1
local function g(x) print("g") return x, x + 1 end
local function f(i)
  repeat
    i += 1
    local a, b = g(i)
  until a > 3 and b > 5
  return i
end
print(f(0))
--@ a2
local function g(x) print("g") return x, x + 1 end
local function f(i)
  while true do
    i += 1
    local a, b = g(i)
    if b > 5 then break end
  end
  return i
end
print(f(0))
--@ a3
local function g(x) print("g") return x, x + 1 end
local function f(i)
  repeat
    i += 1
    local a = g(i)
  until a > 3 and a % 2 == 0
  return i
end
print(f(0))
--@ a4
local function g(x) print("g") return x, x + 1 end
local function f(i)
  local a, b = g(i)
  while a < 3 and b < 5 do
    i += 1
    a, b = g(i)
  end
  return i
end
print(f(0))
--@ args-a
local function g(...) return ... end
local function f(t, x, i, c)
	print(g(x < i and x or 5), g(x >= i and x or i))
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false) f(9, 0/0, 2, nil)
--@ args-b
local function g(...) return ... end
local function f(t, x, i, c)
	print(g(c and x or 5), g(t and x or i), g(x and c or i))
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false) f(9, 0/0, 2, nil)
--@ args-e
local function g(...) return ... end
local function f(t, x, i, c)
	g(t).x = c and x or 5
	t[c and x or 5] = g(c and x or 7)
	t.y = { x and c or i, g(x and i or c), k = c and i or x }
	print(t.y[1], t.y.k)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ args-f
local function g(...) return ... end
local function f(t, x, i, c)
	local s = tostring(c and x or 5) .. (x and i or c) .. tostring(t and x or i)
	print(s, #s, (c and x or 5) + (x and i or 6), math.max(c and x or 5, x and i or 6))
	return (c and x or 5), g(c and i or 5)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false) f(9, 0/0, 2, nil)
--@ c1
local function f()
	local n = 2
	local fs = {}
	for i = 1, n do
		n = i * 10
		fs[i] = function() return n end
	end
	print(fs[1](), fs[2]())
end
f()
--@ c10
local function f(q)
	local fs = {}
	for a = 1, 2 do
		local n = a
		local k = 0
		repeat
			k += 1
			n = k * a
			local z = k
			fs[#fs + 1] = function() z += 1 return n + z end
		until z > q or n > 90
		while k > 0 do
			k -= 1
			n = k
			local w = n
			if q > 2 then fs[#fs + 1] = function() w += 1 return n * w end else fs[#fs + 1] = function() return n end end
		end
	end
	for _, g in fs do print(g(), g()) end
end
f(3) f(1)
--@ c11
local function two(a) return a, a + 1 end
local o = { v = 3 }
function o:get(k) return self.v + k end
local function f(q)
	local x = math.max(q, 2)
	local g = function() return x end
	x = 2
	local y = o:get(q)
	local h = function() return y end
	y += x
	local z, w = two(q)
	local k = function() z += 1 return z + w end
	w = 5
	print(g(), h(), k(), x, y, z)
	local fs = {}
	local a, b = two(q)
	local c = o:get(a)
	for i = 1, 2 do
		a = i + b
		c = a
		fs[i] = function() return a, b, c end
		b = i
	end
	for _, u in fs do print(u()) end
end
f(1)
--@ c12
local t = { a = { b = 4, f = function(k) return k * 2 end }, s = "x" }
local function f(q)
	local x = t.a.b
	local g = function() return x end
	x = 2
	local fs = {}
	for i = 1, q do
		local y = t.a.b
		local z = t.a.f(i)
		local w = t.s:rep(i)
		local u = i * 2 + 1
		local m = math.floor(i / 2)
		fs[i] = function() y += 1 z += y w ..= z u += 1 m += u return x, y, z, w, u, m end
		m += 1
	end
	print(g())
	for _, h in fs do print(h()) end
end
f(3)
--@ c13
local function two(a) return a, a + 1 end
local function f(q)
	local fs = {}
	local a, b = two(q)
	local c = two(a)
	local d, e = two(b)
	for i = 1, 3 do
		a = i + b
		c = i * 7
		e = c
		fs[i] = function() return a, b, c, e end
		b = i
	end
	for _, u in fs do print(u()) end
	local n = 1
	local g = function() return n end
	n = two(9)
	print(g())
	n = two(10)
	return g
end
print(f(1)())
--@ c2
local t = {1,2}
local fs = {}
for k in next, t do
	t = {k}
	fs[k] = function() return t[1] end
end
print(fs[1](), fs[2]())
--@ c3
local v = 1
local copy = v
local fs = {}
for i = 1, 2 do
	v = i
	fs[i] = function() return v end
end
print(fs[1](), copy)
--@ c4
local fs = {}
local function f(p, q)
	local n
	for i = 1, q do
		n = i * p
		fs[i] = function() return n end
	end
	print(fs[1](), fs[2]())
end
f(3, 2)
--@ c5
local function f(q)
	local n = 7
	local fs = {}
	for i = 1, q do
		n = 0
		if fs[1] then print("prev", fs[1]()) end
		n = i * 2
		fs[i] = function() return n end
	end
	print(fs[1](), fs[2]())
end
f(3)
--@ c6
local function f(p, q)
	local fs = {}
	for i = 1, q do
		p = i * 2
		fs[i] = function() return p end
	end
	print(fs[1](), fs[2]())
end
f(3, 2)
--@ c7
local function f(q)
	local fs = {}
	for a = 1, 2 do
		local n = a
		print(n)
		for i = 1, q do
			n = i * a
			fs[#fs + 1] = function() return n end
		end
	end
	for _, g in fs do print(g()) end
end
f(3)
--@ c8
local function f(q, c)
	local n = 2
	local fs = {}
	if c then n = 3 end
	local i = 0
	while i < q do
		i += 1
		if i == 2 then continue end
		n = i * 10
		table.insert(fs, function() n += 1 return n end)
		if i > 4 then break end
	end
	for _, g in fs do print(g()) end
end
f(3, true) f(9, false)
--@ c9
local function f(q)
	local n, m = pcall(error, "x")
	local fs = {}
	repeat
		q -= 1
		n = q
		fs[#fs + 1] = function() return n, m end
	until q < 1
	for _, g in fs do print(g()) end
end
f(3)
--@ cell-after-operand
local Players = game
local spawnPart = workspace:WaitForChild("SpawnLocation")
local points = {}
local active = spawnPart
local function get() return active end
local function set(v) active = v end
set(points)
print(get(), Players)
--@ choice-or-captured
local function g(...) print("g", ...) return (...) end
local function f(a, b, x, y)
    local function s(q) a = q return q end
    local v = y * 3 + s(-(b // 2) or g(b, a + 7))
    v = (v + s((if (a <= a) == (b < a) then s(a) else math.min(y, y)) or math.floor(g(y)))) % 97
    print(v, a)
    local t = {}
    if t[1] ~= nil then t[2] = 1 else
        local r = b % 3 == 0
        while r do t = { g(1) } r = false end
    end
    return v
end
print(f(1, 5, 2, 3)) print(f(4, 9, false, 3))
--@ choice-or
local function g(...) print("g", ...) return (...) end
local function h() print("h") return 7 end
local function f(a, b, x, y)
    local v = 1
    v = v * 3 + g((if a == b then g(x) else math.min(y, y)) or h())
    print(v)
    print(g((if a == b then x else y) or h()), g((if a then x else y) and h()))
    local w = { g((if a == b then x else y) or h()), k = 1 }
    print(#w, w.k)
    local z = (if a == b then g(x) else y) or h()
    print(z)
    return ((if a == b then x else g(y)) or h()) + 1
end
print(f(1, 1, 2, 3)) print(f(1, 1, false, 3)) print(f(1, 2, false, 3))
--@ d1
local function f(n)
	local a = n
	local function mod() a = a * 2 return 1 end
	local t = {a, mod(), a, mod()}
	print(unpack(t))
	a = mod()
end
f(3)
--@ d2
local function f(n)
	local a = n
	local function mod() a = a * 2 return 1 end
	local t = {}
	t[1], t[2] = a, mod()
	local x, y = a, mod()
	local s = {}
	local p = a
	local q = mod()
	s[1] = p
	s[2] = q
	print(t[1], t[2], x, y, s[1], s[2])
	a = mod()
end
f(3)
--@ d3
local function f(n)
	local a = n
	local function mod(k) a = a * 2 + k return a end
	local function two(k) return k, k + 1 end
	local t = {a, mod(1), x = mod(2), a, mod(a)}
	print(t[1], t[2], t[3], t[4], t.x)
	print(a, mod(3), a, mod(4))
	print(a .. ":" .. mod(5) .. ":" .. a)
	local s = {a, two(mod(1))}
	print(unpack(s))
	local u = {mod(1), {mod(2), a}, a, (two(a))}
	print(u[1], u[2][1], u[2][2], u[3], u[4])
	a = mod(9)
	return a, mod(2), a
end
print(f(3))
--@ e1
local function g(a) return a, a + 1 end
local function f(a) if a > 1 then return g(a) end return 0 end
local function run(t) for _, v in t do local x, y = f(v) print(x, y) end end
run({0, 2})
--@ e2
local function g(a) return a, a + 1, a * 2 end
local o = {}
function o:m(a) return a, -a end
local function f(a) if a > 1 then return g(a) elseif a < 0 then return o:m(a) end return 0 end
local function h(a, ...) if a > 1 then return g(a) end return a end
local function run(t, ...)
	for _, v in t do
		local x, y, z = f(v)
		print(x, y, z)
		local p, q
		if v > 0 then p, q = g(v) else q = v end
		print(p, q)
		local r
		if v > 0 then local a, b = g(v) r = a + b end
		print(r)
		local s, u
		if v > 1 then s, u = ... end
		print(s, u)
	end
	local n = 0
	repeat
		n += 1
		local a, b
		if n > 2 then a, b = g(n) else a, b = o:m(n) end
	until a > 3 or b == 4
	print(n)
end
run({0, 2, -3}, 7, 8, 9)
--@ exprs-a
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	o:m(c and x or i, 5):m(g(c and x or 1), g(x and i or 3)):m()
	o.k = o:m(c and x or i)
	o:m(o:v(c and x or i))
	local r = o:v(g(c and x or i), t and i or x)
	print(r)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-b
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	local q = { a = c and g(x) or 1, b = g(c and 1 or 2), g(c and 3 or 4), x and i or 5 }
	print(q.a, q.b, q[1], q[2])
	t[#t + 1] = g(c and x or i)
	t[#t + 1] = c and x or i
	print(#t, t[#t])
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-c
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	if g(c and x or i) == 2 then print("two") end
	if g(c and x or i) and g(x and nil or c) then print("both") end
	local n = 0
	while g(c and n < 2 or n < 1) do n += 1 end
	print(n)
	repeat n -= 1 until g(c and n < 0 or n < 1)
	print(n)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-d
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	print(if c then x else i, if x == 1 then "a" elseif x == 2 then "b" else "c")
	print(g(if c then x else i), g(if x == 1 then "a" elseif x == 2 then "b" else "c"))
	return g(if c then x else i), if c then g(x) else g(i)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-e
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	g(function() return c and x or i end)(1)
	print((c and g or print)(c and x or i, 4))
	print(`{c and x or i} {g(x and i or 1)}`, (c and "yes" or "no"):upper(), #(c and "yes" or "no"))
	print(tostring(c and x or i):rep(c and 2 or 3), -(c and x or i), not (c and x or nil))
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-h
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	print(x == 1, x < i, g(x == 1), g(x ~= i), g(x == 1, i == 2), not x == 1)
	print(g(x == 1 or i == 3), g(x == 1 and i == 2), g(t[1] == 2 and x > 0))
	o:m(x == 1, x < i and c)
	return x == 1, g(x == i)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-i
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	pcall(function(a) print(a) end, c and x or i)
	print(select(2, pcall(g, c and x or i, x and 5 or 6)))
	print(table.concat({ c and "a" or "b", x == 1 and "c" or "d" }, c and "," or ";"))
	print(string.format("%s %d", c and "on" or "off", x and i or 0))
	table.insert(t, c and x or i)
	table.insert(t, 1, g(c and x or i))
	print(t[1], t[#t])
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ exprs-j
local function g(...) return ... end
local o = {}
function o:m(...) print("m", ...) return self end
function o:v(...) return select("#", ...), ... end
local function f(t, x, i, c)
	local a, b = c and x or i, x and i or 0
	print(a, b)
	local d, e = g(c and x or i, x and i or 0)
	print(d, e)
	a, b = g(c and b or a), g(x == 1 and a or b)
	print(a, b)
	a = math.max(a, c and b or d) + math.min(c and 1 or 2, b)
	print(a)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ f1
local function f(a, t)
	if a == 1 then end
	if a == 2 then end
	if a ~= 3 then else end
	if a < 4 then end
	if t then print("m") end
	return a
end
print(f(1, true), f(2, false), f(9, true))
--@ f2
local function f(a, t)
	if a == 0 then end
	if a == 1 then end
	if a == 2 then end
	if a == 3 then end
	if a == 4 then end
	if a == 5 then end
	if a == 6 then end
	if a == 7 then end
	if a == 8 then end
	if a == 9 then end
	if a == 10 then end
	if a == 11 then end
	if a == 12 then end
	if a == 13 then end
	if a == 14 then end
	if a == 15 then end
	if a == 16 then end
	if a == 17 then end
	if a == 18 then end
	if a == 19 then end
	if a == 20 then end
	if a == 21 then end
	if t then print('m') end
	return a
end
print(f(1, true), f(2, false))
--@ f3
local mt = { __eq = function(a, b) print("eq", a.n, b.n) return a.n == b.n end, __lt = function(a, b) print("lt") return a.n < b.n end }
local function o(n) return setmetatable({ n = n }, mt) end
local function f(a, b, c)
	if a == b then end
	if a < c then end
	if a.n == 1 and b.n == 2 then elseif c.n == 3 then end
	local x = a.n < b.n and false
	local y = a.n == b.n or true
	local z = not (a.n < b.n) or false
	local w = (a.n < b.n) and true
	while a.n == 5 do end
	return x, y, z, w
end
print(f(o(1), o(1), o(3)))
print(f(o(1), o(2), o(0)))
--@ f4
local mt = { __eq = function(a, b) print("eq", a.n, b.n) return a.n == b.n end, __lt = function(a, b) print("lt", a.n, b.n) return a.n < b.n end }
local function o(n) return setmetatable({ n = n }, mt) end
local function f(a, b, c)
	if a.n == 1 and a == b then end
	if a.n == 1 or a == b then end
	if a.n == 1 and b.n == 2 and a < c then end
	if a.n == 1 then if a == b then end if a < c then end end
	if a.n == 1 then if a == b then end else if a < c then end end
	if a.n == 1 then if a == b then end elseif a < c then print("p") end
	for i = 1, 2 do
		if a.n == i or a == b then continue end
	end
	return (a.n == 1 and b.n == 2) or c.n == 3
end
print(f(o(1), o(1), o(3)))
print(f(o(1), o(2), o(0)))
print(f(o(2), o(2), o(3)))
--@ locals-cond
local function f(o, c, g)
    local r = {}
    r.team = if o.team then o.team.name else "solo"
    r.gear = if #o.gear > 0 then o.gear else { "none" }
    r.ready = o.level and o.level > 5 and "yes" or "no"
    r.c = type(o.c) == "string" and o.c or "x"
    r.d = type(o.d) == "string" and o.d or "y"
    local s = type(o.d) == "string" and o.d or "z"
    r.e = s
    print(s, r.e)
    if #o.gear > 1 then r.f = g else r.f = c end
    return r
end
local r = f({ gear = {}, level = 3 }, 1, 2)
print(r.team, r.gear[1], r.ready, r.c, r.d, r.f)
--@ locals-keep
local function g(...) return ... end
local function f(c, a, b, t)
    local v = c and a or b
    t.k = v
    print(t.k)
    local w = c and a or b
    if w == 1 then print("one") end
    print(a)
    local z = (c and a or b) + 1
    print(z)
    if (c and a or b) == 2 then print("two") end
    local q = c and a or b
    local r = q * 2
    print(r)
    local m = c and t or {}
    m.x = 5
    print(m.x)
    local n = c and a or b
    local o = `{n}!`
    print(o)
    for i = 1, 2 do
        local s = c and i or b
        t[i] = s
        print(t[i])
    end
end
f(true, 1, 2, {}) f(false, 1, 2, {})
--@ locals-pair
local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function f(a, b)
    local d = b
    local v = (a > 3) and (d // 16) or bit32.bor((pair(d)) % 256, 170)
    return v
end
print(pcall(f, 1, 1000))
print(pcall(f, 5, 1000))
--@ locals-ret
local function f(part, c)
    local h = part.x
    return { target = h }
end
local function g(part, c)
    local h = c and part.x or 5
    return { target = h, k = c }
end
local function h(part, c)
    local r = {}
    local v = c and part.x or 5
    r.a = v
    local w = c and 1 or 2
    r.b = w
    print(r.a, r.b)
    return r
end
print(f({ x = 1 }, true).target, g({ x = 1 }, true).target, h({ x = 3 }, false).a)
--@ logic
local function g(...) return ... end
local function f(a, b, c, n, m)
    print(g(a and n < 2 or m < 1), g(a or b or c), g(a and b and c), a or (b or c), a and (b and c))
    print(g(a and n < 2 and true or c), g((a or b) and true or c), g((a == b or n > m) and true or c))
    print(if a == 1 then "x" elseif b == 2 then "y" elseif c == 3 then "z" else "w")
    print(`{g(n and m or 1)}{g(n, m)}`, `{(g(n, m))}`, `a{n and m or 3}b`)
    local s = if a then true else n < m
    local t = if n < m then true else c
    local u = if n < m and a then true else c
    print(s, t, u)
    while g(a and n < 2 or m < 1) do n += 1 m += 1 end
    return (n == 1 or n == 2) and true or false
end
print(f(1, 2, 3, 0, 0)) print(f(nil, 2, 3, 5, 0)) print(f(false, false, nil, 1, 5)) print(f(false, 1, 1, 1, 5))
--@ merge-over-read-local
local function update(f, m, gate)
    local innovation = m - f.x
    if innovation * innovation > gate then
        f.r += 1
        return false
    end
    f.x = f.x + innovation
    return true
end
local function run(f, readings, gate)
    local trace = {}
    for i, z in ipairs(readings) do
        local accepted = update(f, z, gate)
        trace[i] = accepted and string.format("%.3f", f.x) or "x"
    end
    return trace
end
print(table.concat(run({ x = 0, r = 0 }, { 1, 2, 30 }, 9), " "))
--@ merged-names
local function f(c, a, b, t)
    local first = c and a or b
    print(first, first)
    local second = if c then a else b
    print(second)
    local third = a
    if c then third = b end
    print(third)
    local fourth
    if c then fourth = 1 else fourth = 2 end
    print(fourth)
    return first
end
f(true, 1, 2, {}) f(false, 1, 2, {})
--@ p3
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	print(g(type(t) == "table" and t[1] or x))
end
print(f({ 2, 3 }, 1, 2, true))
--@ p4
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	print(g(c and t[1] or x))
end
print(f({ 2, 3 }, 1, 2, true))
--@ p5
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	g(type(t) == "table" and t[1] or x)
end
print(f({ 2, 3 }, 1, 2, true))
--@ p6
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	local r = g(c and t[1] or x)
	print(r)
end
print(f({ 2, 3 }, 1, 2, true))
--@ p7
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	for i, w in ipairs(c and t or { t }) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ p8
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	for i, w in ipairs(t or {}) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ p9
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	return g(i < 4 and i or 0)
end
print(f({ 2, 3 }, 1, 2, true))
--@ pa
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	print(g(c and t[1] or x))
	print(g(c and t[2] or x))
end
print(f({ 2, 3 }, 1, 2, true))
--@ pb
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	for i, w in ipairs(t or {}) do print(i, w) end
	for i, w in ipairs(t or {}) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ pc
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	local q = { g(i < 4 and i or 0) }
	print(#q)
end
print(f({ 2, 3 }, 1, 2, true))
--@ pd
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	g(c and pairs or next)(t)
end
print(f({ 2, 3 }, 1, 2, true))
--@ pe
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	o:m(c and t[1] or x)
end
print(f({ 2, 3 }, 1, 2, true))
--@ pf
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	print(x, c and 1 or 2)
	print(x, c and 1 or 2)
end
print(f({ 2, 3 }, 1, 2, true))
--@ pg
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	print(g(c and #t or x), 5)
end
print(f({ 2, 3 }, 1, 2, true))
--@ ph
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	print(g(c and g(1) or x), 5)
end
print(f({ 2, 3 }, 1, 2, true))
--@ pi
local function g(...) return ... end
local o = {}
function o:m(a) print(a) end
local function f(t, x, i, c)
	t[c and 1 or 2] = g(c and 3 or 4)
end
print(f({ 2, 3 }, 1, 2, true))
--@ r1
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in ipairs(x == 1 and t or { t }) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ r2
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in ipairs(x == 1 and t or {}) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ r3
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in ipairs(c and t or { t }) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ r4
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in g(x == 1 and t or { t }) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ r5
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in x == 1 and t or { t } do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ r7
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in ipairs(x == 1 and t or t[1]) do print(i, w) end
end
print(f({ 2, 3 }, 1, 2, true))
--@ r8
local function f(t)
  for i, w in ipairs(type(t) == "table" and t or {t}) do
    print(i, w)
  end
end
f({2,3}) f(4)
--@ r9
local function g(...) return ... end
local function f(t, x, i, c)
	for i, w in ipairs(type(t) == "table" and t or { t }) do print(i, w) end
	print(g(x < i and x or 5), g(x >= i and x or i), g(x ~= 1 and c or i), g(not (x < i) and c or i))
	local z = x < i and t or { x }
	print(#z)
	for _, w in pairs(x < i and t or { x }) do print(w) end
	local y
	if x == 1 then y = i else y = c or i end
	print(y)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false) f(9, 0/0, 2, nil)
--@ reuse
local function g(...) return ... end
local function f(o, c, x)
    local s = g(x)
    print(s)
    local q = g(c)
    print(q, o)
end
local function f2(o, c, x)
    local s = `{x}`
    print(s)
    o.a = 1
    local q = math.max(x + 1, #o)
    print(q)
end
local function f3(o, c, x)
    local s = `{x}`
    print(s)
    local q = math.max(x + 1, #o)
    print(q)
    return q
end
local function f4(o, c, x)
    local s = x + 1
    print(s)
    local q = x * 2
    print(q)
    return q
end
f(1, 2, 3) f2({}, 2, 3) f3({}, 2, 3) f4(1, 2, 3)
--@ stores-a
local function g(...) return ... end
local o = { items = {}, n = 0 }
local function f(t, x, i, c)
	o.items[x] = c and x or i
	o.items[x + 1] = g(c and x or i)
	t[#t + 1] = c and x or i
	t[#t + 1] = if c then x else i
	o.items[g(x)] = c and 1 or 2
	o.items.k = c and 1 or 2
	print(#t, o.items[x], o.items[x + 1], o.items.k)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ stores-b
local function g(...) return ... end
local o = { items = {}, n = 0 }
local function f(t, x, i, c)
	local k = #t + 1
	t[k] = c and x or i
	local s = o.items
	s[x] = c and x or i
	print(#t, o.items[x], k)
	local m = o.items
	m.z = c and 3 or 4
	print(o.items.z)
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ stores-c
local function g(...) return ... end
local o = { items = {}, n = 0 }
local function f(t, x, i, c)
	o.n += c and 1 or 2
	o.items[x] = (o.items[x] or 0) + (c and 1 or 2)
	t[1] += c and x or i
	o.n = o.n * 2 + (x == 1 and i or 0)
	print(o.n, o.items[x], t[1])
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ stores-d
local function g(...) return ... end
local o = { items = {}, n = 0 }
local function f(t, x, i, c)
	for j = 1, 3 do
		t[j] = j % 2 == 0 and x or i
		o.items[t[j]] = t[j] == x and "x" or "i"
		o[j .. "k"] = g(j == x and c or j)
	end
	print(t[1], t[2], t[3], o.items[1], o.items[2], o["1k"], o["3k"])
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ stores-e
local function g(...) return ... end
local o = { items = {}, n = 0 }
local function f(t, x, i, c)
	local r = { o = {} }
	r.o.p = c and x or i
	r.o[x] = { a = c and x or i, b = g(x) }
	r.o.q = { c and x or i, x and 3 or 4, g(c and 4 or 5) }
	r.o.w = function() return c and x or i end
	print(r.o.p, r.o[x].a, r.o.q[1], r.o.q[3], r.o.w())
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ stores-h
local function g(...) return ... end
local o = { items = {}, n = 0 }
local function f(t, x, i, c)
	local q = { a = c and g(x) or 1, b = g(c and 1 or 2), c and 3 or 4 }
	print(q.a, q.b, q[1])
	local q2 = { a = c and 1 or 1, b = 5, d = x and i or 5, e = "x" }
	print(q2.a, q2.b, q2.d, q2.e)
	local q3 = { g(x), c and x or 3, g(i) }
	print(#q3, q3[1], q3[2])
	return { ok = c and true or false, v = g(c and x or i), n = { z = c and 1 or 2 } }
end
f({ 2, 3 }, 1, 2, true) f({ 2, 3 }, 2, 2, false)
--@ u1
local function g(...) return ... end
local function f(t, x, i)
	print(g(type(t) == "table" and t[1] or x))
	local r = g(type(t) == "table" and t[1] or x)
	print(r)
	for i, w in ipairs(type(t) == "table" and t or { t }) do print(i, w) end
	for i, w in ipairs(t or {}) do print(i, w) end
	for k, w in pairs(x and t or {}) do print(k, w) end
	for k, w in next, x and t or {} do print(k, w) end
	for k, w in (x and t or {}) do print(k, w) end
	for k, w in g(x and pairs or next)(t) do print(k, w) end
	for n = x and 1 or 2, x or 3 do print(n) end
	local q = { g(i < 4 and i or 0) }
	print(#q, q[1])
	local s = { 1, 2, g(i < 4 and i or 0) }
	print(#s, s[3])
	return g(i < 4 and i or 0)
end
print(f({ 2, 3 }, 1, 2))
--@ u2
local function f(v, i, c)
	for _, v in c do
		local r = { v(i < 4 and i or 0) }
		if r[1] then print(unpack(r)) end
	end
	local a = { string.byte("hello", i or 1, c and -1 or 2) }
	print(#a)

	return a
end
f(nil, 2, { function(x) return x, 1 end })
--@ u3
local function g(...) return ... end
local function f(t, x, c)
	local a = g(c and 1 or 2)
	local b = g(c and 3 or 4, x and 5 or 6)
	print(a, b)
	local s = "a" .. (c and "x" or "y") .. g(c and "z" or "w")
	print(s)
	local s2 = "b" .. (c and "x" or "y")
	print(s2)
	if x then
		local q = g(c and 1 or 2)
		print(q)
	else
		print(g(c and 1 or 2) + g(x and 1 or 2))
	end
	local l = { c and 1 or 2, x and 3 or 4 }
	local l2 = { c and 1 or 2, g(x and 3 or 4) }
	print(l[1], l2[2])
	for i = c and 1 or 2, 3 do print(i) end
	for i = c and 1 or 2, x and 3 or 4 do print(i) end
	local v = c and 1 or 2
	v += x and 1 or 2
	print(v)
	v = x and v or 5
	print(v)
	local w = x or c
	if w then print(w) end
	w = c or x
	return w, g(c and 1 or 2)
end
print(f({ 2, 3 }, 1, true)) print(f({ 2, 3 }, nil, false)) print(f({}, 2, false))
--@ x1
export local total = 0
local function f() total += 1 end
f() f()
print(total)
--@ x2
export local total = 0
local list = {1}
for _, v in list do
	list[v] = function() total += 1 return v end
end
print(list[1](), list[1](), total)
--@ x3
export local total = 0
export local list = {}
local other = 5
export function bump(by)
	total += by
	local function inner(k)
		total = total + k
		list[#list + 1] = function() total -= 1 other += 1 return total end
		return other
	end
	return inner(by * 2)
end
for i = 1, 3 do
	bump(i)
	total *= 2
end
print(total, #list, list[1](), list[2](), other)
total = 100
print(list[3](), total)
--@ z1
local t = {}
repeat
    local v2 = 448
    local v3 = (if t.field then t else function() return v2 end)
    while v3() == 1 do
    end
until function() return 1 end
print(1)
--@ z2
local t = {}
repeat
    repeat
        local v2 = 448
        local v3 = (if t.field then t else function() return v2 end)
        while v3() == 1 do
        end
    until function() return 1 end
until function() return 2 end
print(1)
--@ z3
local t = {}
repeat
    local v0, v1, v2 = tostring, t, 448
    local v3 = (if v1.field then (math) else function(...) return v2 end)
    while v3() == 1 do
    end
until function() return 1 end
print(1)
--@ z4
local t = {}
repeat
    local v0, v1, v2 = tostring, t, 448
    local v3 = (if v1.field then (math) else tostring)
    while v3(1) == 1 do
    end
until t
print(1)
--@ z5
local n = 0
local function mk(k) return { get = function() n += 1; return n < k end } end
local function f(t)
    repeat
        local v2 = 448
        local v3 = (if t.field then t.other else { get = function() n += 1 return n < v2 end })
        while v3:get() do
        end
    until n > 1
    return n
end
print(f({}), f({ field = true, other = mk(9) }))
--@ z6a
local n = 0
local function mk(k) return { get = function() n += 1; return n < k end } end
local function f(t)
    local v3 = if t.field then t.other else mk(3)
    while v3:get() do
    end
    return n
end
print(f({}), f({ field = true, other = mk(9) }))
--@ z6b
local n = 0
local function mk(k) return { get = function() n += 1; return n < k end } end
local function f(t)
    local v2 = 448
    local v3 = if t.field then t.other else { get = function() n += 1; return n < v2 % 5 end }
    while v3:get() do
    end
    return n
end
print(f({}), f({ field = true, other = mk(9) }))
--@ z6c
local n = 0
local function mk(k) return { get = function() n += 1; return n < k end } end
local function f(t)
    repeat
        local v3 = if t.field then t.other else mk(3)
        while v3:get() do
        end
    until n > 1
    return n
end
print(f({}), f({ field = true, other = mk(9) }))
--@ z6d
local n = 0
local function mk(k) return { get = function() n += 1; return n < k end } end
local function f(t)
    repeat
        local a, b = t.field, 5
        local v3 = if a then t.other else setmetatable({}, { __index = function(_, k) return function() n += 1; return n < b end end })
        while v3:get() do
        end
    until n > 1
    return n
end
print(f({}), f({ field = true, other = mk(9) }))
--@ z6e
local n = 0
local function mk(k) return { get = function() n += 1; return n < k end } end
local function f(t)
    repeat
        local v3 = if t.field then t.other else mk(3)
        while v3:get() do
        end
    until function() return t end
    return n
end
print(f({}), f({ field = true, other = mk(9) }))
