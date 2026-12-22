--@ argument_order
local count = 0
local probe = setmetatable({}, {
	__index = function(_, key)
		count += 1
		return key
	end,
})
local target = {}
function target:show(...)
	return table.concat({...}, " ")
end

print(target:show(count, probe.a, count, math.max(count, #probe.bc), count))
print(count, probe.d, ({count, probe.e, count})[3])
--@ call_in_table_past_write
local function run()
	local mode = "first"
	local function current()
		return mode
	end
	local box = {current()}
	mode = "second"
	return box
end

print(run()[1])
--@ call_member_reassigned
local function first(list)
	return list
end

local function run(a)
	local got = first({a})
	a = a + 1
	return got[1] * 100 + a
end

print(run(3))
--@ captured_register_reuse
local function run(flag)
	local out = {}
	do
		local inner = 1
		out[1] = function()
			inner += 1
			return inner
		end
	end
	for i = 1, 2 do
		local other = i * 10
		if flag then
			other += 1
		end
		out[#out + 1] = other
	end
	return out
end

local out = run(true)
print(out[1](), out[1](), out[2], out[3])
--@ constructor_after_captured_write
local function run()
	local stage = "a"
	local function current()
		return stage
	end
	local t = {}
	t[1] = stage
	stage = "b"
	t[2] = current()
	return t
end

local t = run()
print(t[1], t[2])
--@ constructor_copy_before_call
local function run()
	local total = 0
	local function add(n)
		total += n
		return total
	end
	local t = {}
	t.x = add(1)
	local seen = total
	t.y = add(2)
	return t, seen
end

local t, seen = run()
print(t.x, t.y, seen)
--@ constructor_store_order
local order = {}
local source = setmetatable({}, {
	__index = function(_, key)
		order[#order + 1] = key
		return key
	end,
})

local function run()
	local t = {}
	local a = source.x
	t.b = source.y
	t[1] = a
	return t
end

local t = run()
print(t[1], t.b, table.concat(order, " "))
--@ copied_parameter
local function mix(a)
	local c = a
	local d = c
	local e = d
	a = a * 2
	c = a
	d = c
	return e * 100 + a + c + d
end

print(mix(5))
--@ late_local_read
local function run()
	local count = 1
	local function bump()
		count += 10
		return 1
	end
	local before = count
	local sum = before + bump()
	return sum, count
end

print(run())
--@ member_reassigned
local function wrap(a)
	local t = {a}
	a = 0
	return t
end

local function make(name, size)
	local record = {name = name, size = size}
	name = "changed"
	size = size + 1
	return record
end

local r = make("box", 3)
print(wrap(7)[1], r.name, r.size)
--@ metamethod_snapshot
local hits = 0
local log = setmetatable({}, {
	__newindex = function(_, _, value)
		hits += value
	end,
})

local function stored()
	local before = hits
	log.a = 5
	log.b = 7
	return before
end

local function indexed()
	local seen = 1
	local probe = setmetatable({}, {
		__index = function(_, key)
			seen += 1
			return key
		end,
	})
	local first = seen
	local key = probe.x
	return first, key, seen
end

print(stored(), hits)
print(indexed())
--@ method_receiver_snapshot
local function run()
	local current = {
		name = "old",
		get = function(self)
			return self.name
		end,
	}
	local function swap()
		current = {name = "new", get = current.get}
		return 0
	end
	local held = current
	return held:get(swap()), current.name
end

print(run())
--@ parameter_table_default
local function size(options, replace)
	if replace then
		options = {size = 1}
	end
	return options.size
end

print(size({size = 9}, true), size({size = 4}, false))
