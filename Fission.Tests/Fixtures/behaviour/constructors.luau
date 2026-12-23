--@ constructors-with-fields-and-items
local log = {}
local function g(x, ...) log[#log + 1] = tostring(x); return x, ... end
local function dump(t)
	if type(t) ~= "table" then return tostring(t) end
	local keys = {}
	for k in t do keys[#keys + 1] = tostring(k) .. "=" .. dump(t[k]) end
	table.sort(keys)
	return "{" .. table.concat(keys, ",") .. "}"
end
local function nested(c, d, ...)
	local t = { { g(1), [g("p")] = g("q"), if c then g(3) else g(4), g(5, 6) }, { if d then 1 else 2, x = c and g(7) or g(8), ... }, [g(2)] = g(9), if c then ... else 0 }
	log[#log + 1] = tostring(#t)
	return t, #t
end
local function positions(c, ...)
	local t = { [1] = g("a"), g("b"), [2] = g("c"), if c then g("d") else false, [g(3)] = "e", ... }
	return t, t
end
local function long(c, ...)
	local t = { g(1), g(2), 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, if c then 16 else g(16), 17, [g(17)] = g("k"), if c then g(18) else nil, g(19, ...) }
	return t, t
end
local function chosen(read, c, d, ...)
	local kept, version = read("saved"), 0
	if c then
		local function get(k, ...) return read(k, c, ...) end
		kept, version = { [get("id")] = d, if d then get("title") else false, get("rest", ...) }, get("version")
	end
	return kept, version
end
local function made(c, d)
	local t = { [c and "a" or "b"] = g(5), g(1), g(2), title = g(6), if d then 5 else 6 }
	return t, t
end
print(dump((nested(true, false, 10, 20))), dump((nested(false, true, 10, 20))), dump((nested(nil, nil))))
print(dump((positions(true, 10, 20))), dump((positions(false))))
print(dump((long(true, 10, 20))), dump((long(false))))
print(dump((chosen(g, true, 4, 10, 20))), dump((chosen(g, 1, false))), chosen(g, false))
print(dump((made(true, false))), dump((made(false, true))))
print(table.concat(log, " "))
--@ guarded-assignments
local function g(x) print("g", x) return x end
local function run(x, y, m)
	local n = g(1)
	if x > 1 and y then n = m end
	if x > 1 and x < g(3) then n = x end
	local found = false
	if x > 2 and y then found = true end
	local kept = false
	if x > 2 and y then kept = g(3) end
	local size = 5
	if x > 2 and y then size = 6 end
	local v = x > 2 and y
	local u = x > 2 and y and m or n
	local t = if x > 2 and y then m else n
	if x < 3 and y then t = x end
	y = x and y and m
	m = m or x and y
	return n, found, kept, size, v, u, t, y, m
end
for x = 1, 4 do
	print(run(x, true, 7))
	print(run(x, false, 7))
	print(run(x, nil, nil))
end
