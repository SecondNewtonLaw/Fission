--@ boolean_of_value
local function truth(x)
	local ok = x and true or false
	return ok
end

local function lie(x)
	local ok = not x and true or false
	return ok
end

local function named(x)
	local r = if x then true else false
	local s = if x then false else true
	return r, s
end

local function compared(x)
	local ok = x == 1 and true or false
	return ok
end

print(truth(5), truth(nil), truth(false), truth("a"), truth(true))
print(lie(5), lie(nil), lie(false))
print(named(0), named(nil), named(false))
print(compared(1), compared(5), compared(nil))
--@ chain_value_read_later
local reads = 0
local source = setmetatable({}, {
	__index = function(_, key)
		reads += 1
		return if key == "missing" then nil else reads
	end,
})

local function both(a, key)
	if a then
		local n = source[key]
		if n then
			return n + n
		end
	end
	return "none"
end

local function either(a, key)
	local n
	if not a then
		n = source[key]
		if not n then
			return "none"
		end
	end
	return n, n
end

local function default(key)
	local n = source[key]
	if n == nil then
		n = "default"
	end
	return n
end

print(both(true, "x"), reads)
print(both(true, "missing"), reads)
print(both(false, "x"), reads)
print(either(false, "x"))
print(either(false, "missing"))
print(either(true, "x"))
print(default("missing"), default("x"), reads)
--@ closure_in_condition
local function check(a, c)
	if a and type(c or function() end) == "function" then
		return "yes"
	end
	return "no"
end

local function same(a, f)
	if a and (f or function() return 2 end)() == 2 then
		return "two"
	end
	return "other"
end

local function present(a, b)
	if a and (b or function() end) then
		return "some"
	end
	return "none"
end

print(check(true, false), check(true, 5), check(false, false), check(true, print))
print(same(true, nil), same(true, function() return 3 end), same(false, nil))
print(present(true, nil), present(true, 1), present(nil, 1))
--@ constant_test_value_read_later
local function off(a)
	local seen = {}
	if a then
		table.insert(seen, "a")
	else
		local on = false
		if on then
			table.insert(seen, "on")
		end
		table.insert(seen, tostring(on))
	end
	return table.concat(seen, ",")
end

local function never(a, b)
	if a or (false and b) then
		return "body"
	end
	return "rest"
end

print(off(true), off(false), off(nil))
print(never(true, true), never(false, true), never(nil, nil))
--@ join_after_loop
local function sum(list, skip, limit)
	local total = 0
	if skip then
		total = -1
	else
		for _, v in list do
			if v > limit then
				break
			end
			total += v
		end
	end
	total *= 2
	return total
end

local function search(list, want)
	local at = 0
	if want ~= nil then
		while true do
			at += 1
			if list[at] == want then
				break
			end
			if at >= #list then
				return "absent"
			end
		end
	end
	local tail = 0
	for i = at, #list do
		tail += i
	end
	return at, tail
end

local function two(a, n)
	local log = {}
	if a then
		table.insert(log, "a")
	end
	for i = 1, n do
		if i % 2 == 0 then
			table.insert(log, i)
		end
	end
	table.insert(log, "end")
	return table.concat(log, " ")
end

print(sum({ 1, 2, 9, 4 }, false, 5), sum({ 1, 2 }, true, 5), sum({}, false, 1))
print(search({ 4, 5, 6 }, 5))
print(search({ 4, 5, 6 }, 7))
print(search({ 4, 5, 6 }, nil))
print(two(true, 4), two(false, 4), two(true, 0))
--@ loop_guards
local function drain(queue)
	local log = {}
	while true do
		local item = table.remove(queue, 1)
		if item == "skip" then
			table.insert(log, "-")
			continue
		end
		if item == nil then
			return table.concat(log, " ")
		elseif item == "twice" then
			table.insert(log, "t")
			table.insert(log, "t")
		else
			if #item > 3 then
				table.insert(log, "long")
				continue
			end
			table.insert(log, item)
		end
		table.insert(log, ".")
	end
end

local function pairsOf(n, m)
	local count, last = 0, "none"
	for i = 1, n do
		for j = 1, m do
			if j == i then
				continue
			end
			if i + j > 6 then
				break
			end
			count += 1
			last = i .. "/" .. j
		end
		if i == 4 then
			last = last .. "!"
		end
	end
	return count, last
end

local function untilDone(limit)
	local i, odd = 0, 0
	repeat
		i += 1
		if i % 2 == 0 then
			continue
		end
		odd += i
	until i >= limit or odd > 20
	return i, odd
end

print(drain({ "a", "skip", "twice", "wide", "b" }))
print(drain({}))
print(pairsOf(5, 4))
print(untilDone(5))
print(untilDone(50))
--@ merged_local_in_arms
local function name(n)
	local r
	if n < 10 then
		if n < 5 then
			r = "low"
		else
			r = "mid"
		end
	else
		local half = n / 2
		if half > 10 then
			r = "high" .. half
		end
	end
	return r
end

local function twice(list)
	local out = {}
	for _, v in list do
		local label = "none"
		if v then
			if v == true then
				label = "true"
			else
				label = v
			end
			table.insert(out, function()
				return label
			end)
		end
		label = label .. "!"
	end
	local names = {}
	for i, f in out do
		names[i] = f()
	end
	return table.concat(names, " ")
end

print(name(1), name(7), name(12), name(40))
print(twice({ true, "x", false, "y" }))
--@ nested_tests_share_tail
local function route(a, b, c)
	local log = {}
	if a then
		if b then
			table.insert(log, "ab")
		elseif c then
			table.insert(log, "ac")
			if #log > 1 then
				return "early"
			end
		else
			return "a"
		end
		table.insert(log, "a-end")
	elseif b and c or not b and not c then
		table.insert(log, "equal")
	end
	table.insert(log, "end")
	return table.concat(log, " ")
end

local function value(a, b, c)
	local v = (a and b) or (if c then a else "z")
	local w = a and (b or c) or not c
	return tostring(v) .. "/" .. tostring(w)
end

for _, a in { true, false } do
	for _, b in { true, false } do
		for _, c in { true, false } do
			print(route(a, b, c), value(a, b, c))
		end
	end
end
--@ value_read_twice
local calls = 0
local function first(v)
	calls += 1
	return v
end
local function second()
	calls += 10
	return {}
end
local function id(v)
	return v
end

local function kept(a, v)
	if a then
		local got = first(v) or second()
		if id(got) == got then
			return "same"
		end
	end
	return "different"
end

local function chosen(a, v)
	if a then
		local got = if first(v) then second() else false
		if got and got == id(got) then
			return "table"
		end
	end
	return "nothing"
end

print(kept(true, nil), calls)
print(kept(true, 1), calls)
print(kept(false, 1), calls)
print(chosen(true, 1), calls)
print(chosen(true, nil), calls)
