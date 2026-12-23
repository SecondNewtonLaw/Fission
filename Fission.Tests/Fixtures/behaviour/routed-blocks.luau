--@ captured-choice-per-pass
local function f(a, b)
	local sum = 0
	local fns = {}
	for index = 3, 1, -1 do
		local n = 0
		repeat
			n += 1
			local e = ((sum + n) % 2 == 1 and (sum - n) or (a + index))
			local g = (e + n) + e
			for p = 1, 2 do
				sum = (sum * 3 + p + e) % 97
				e = (e * 3 + sum) % 97
			end
			e = (e * 31 + g) % 97
			table.insert(fns, function(d)
				e = (e * 7 + d) % 97
				return e
			end)
		until n >= 3
	end
	for i, fn in fns do
		sum = (sum * 3 + fn(i)) % 9973
	end
	local x = (b - 5 == sum and sum // 16 or (sum == 64 and a or 255) - a % 7)
	return sum, x
end
print(f(1, 2))
print(f(5, 9))
--@ closure-writes-tested-flag
local function run(series, low, high)
	local on = false
	local log = {}
	local i = 0
	local function set(v)
		if v ~= on then
			on = v
			log[#log + 1] = (v and "+" or "-") .. i
		end
	end
	for _, x in ipairs(series) do
		i += 1
		local other = not (not on and x >= high)
		if other then
			other = not (on and x <= low)
			if other then
				if x > low and not (x < high) then
					log[#log + 1] = "?"
				end
			else
				set(false)
			end
		else
			set(true)
		end
	end
	return on, table.concat(log, ",")
end
print(run({ 1, 4, 6, 9, 7, 5, 3, 2, 8, 9, 0 }, 2, 8))
print(run({ 9, 9, 1 }, 2, 8))
--@ open-call-over-local
local function g(...) return ... end
local function f(list, a, b)
	for i, v in list do
		local r = { g(v, i) }
		do
			local q, x
			if a then x = g(i) else x = g(b) end
			if x then q = g(x) else q = g(b, 1) end
			g(q, x)
		end
		print(unpack(r))
	end
	do
		local q, x = 1, nil
		if a then x = g(b) print(x) else x = g(a) end
		print(q, x)
	end
	print(g(a, b))
	print(select("#", g(a, b, a)))
end
f({ 4, 5 }, false, 7)
f({ 4, 5 }, 3, 7)
--@ results-read-past-loop
local function two(x)
	return x * 3 % 11, x + 1
end
local function run(limit, seed)
	local passes = 0
	repeat
		passes += 1
		local mark = #`{seed}:{passes}`
		seed = (seed * 31 + mark) % 9973
		local high, low = two(seed)
		mark = (mark * 7 + (low or 4)) % 97
		if mark >= limit or (mark ~= high) == (seed % 2 == 0 and passes > 2) then
			return ((if 5 < high then 13 else mark) + (31 - seed)) - (high + low) // 3, seed - (if seed == limit then limit else 31)
		end
		local other, rest = two(mark)
		seed += other - rest
	until passes >= 5 or mark > 90
	return passes, seed
end
for limit = 20, 100, 16 do
	for seed = 1, 6 do
		print(limit, seed, run(limit, seed))
	end
end
