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
--@ a list filled by library calls in a loop is measured in the same loop
local function spell(left)
    local parts = {}
    for _, unit in ipairs({ { 3600, "h" }, { 60, "m" }, { 1, "s" } }) do
        local size, label = unit[1], unit[2]
        local count = left // size
        if count > 0 or (#parts > 0 and size == 1) then
            table.insert(parts, count .. label)
            left -= count * size
        end
    end
    return table.concat(parts, " ")
end
print(spell(3600), spell(61))
local function over(s, sizes)
    local parts = {}
    for _, size in sizes do
        if s > size or (#parts > 0 and size == 1) then
            table.insert(parts, size)
        end
    end
    return #parts
end
print(over(9, { 3, 12, 1 }), over(5, { 3, 12, 15 }))

--@ a table filled by stores hands its keys back in the order the stores left them
local function keys(t)
    local out = {}
    for k in pairs(t) do table.insert(out, tostring(k)) end
    return table.concat(out, " ")
end
local function filled(n)
    local row = {}
    row.width = n
    row.color = 2
    row[12] = 3
    row.depth = 4
    row[1] = 5
    row.label = 6
    row[2] = 7
    return row
end
local function partly(n, more)
    local row = {}
    row.left = n
    row[9] = 2
    row.right = 3
    row[1] = 4
    if more then row.middle = 5 end
    return row
end
local function written(n)
    return { width = n, [12] = 3, depth = 4, [n] = 5, label = 6 }, { width = n, [1] = 3, depth = 4, [2] = 5 }
end
print(keys(filled(1)), keys(partly(1, true)), keys(partly(1, false)))
local a, b = written(3)
print(keys(a), keys(b))
--@ a local hides the library its list is made with
local function three()
    return 1, 2, 3
end
local function count(flag, value)
    local list = { flag and 1 or 2, value or three(), three() }
    local table = #list
    return #list, list[1], list[2], list[5], table
end
local function shown(flag, value)
    local list = { flag and 1 or 2, value or three(), three() }
    local table = #list
    local function get()
        return table
    end
    do
        local table = table + 1
        print(table)
    end
    return list[1], get()
end
local function plain(...)
    local table = { ... }
    return #table, table[1]
end
for turn = 1, 2 do
    print(count(turn == 1, turn == 2 and 4 or nil))
    print(shown(turn == 1, turn == 2 and 4 or nil))
    print(plain(turn, 2))
end
