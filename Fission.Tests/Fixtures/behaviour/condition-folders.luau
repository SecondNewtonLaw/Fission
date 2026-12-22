--@ arm_local_hides_the_outer_one
local function f(c)
	local x = "outer"
	if c then
		local x = "inner"
		print(x)
		return x
	end
	return x
end
print(f(true), f(false))
--@ bare_local_hides_a_value
local function f(c)
	local v = 5
	print(v)
	do
		local v
		if c then
			v = tostring(v)
		else
			v = 1
		end
		print(v)
	end
	return v
end
print(f(true), f(false))
--@ boolean_store_into_a_replaced_table
local box = {}
local old = box
local function swap()
	box = {}
	return true
end
local function run()
	if swap() then
		box.on = true
	else
		box.on = false
	end
end
run()
print(old.on, box.on)
--@ chosen_call_gives_one_argument
local function count(...)
	return select("#", ...)
end
local function pair()
	return "a", "b"
end
local function run(c)
	local v = c
	if v then
		v = pair()
	end
	return count(v), v
end
print(run(true))
print(run(false))
--@ diamond_with_a_list_of_targets
local function f(c)
	local a, b = 0, 9
	if c then
		a, b = 1, 2
	else
		a = 3
	end
	return a, b
end
print(f(true))
print(f(false))
--@ falsy_choice_as_argument
local function show(tag, value)
	print(tag, value)
end
local function run(c, p)
	local v
	if c then
		v = p
	else
		v = "F"
	end
	show("v", v)
	return
end
run(true, false)
run(true, nil)
run(false, 1)
--@ falsy_choice_is_kept
local function choose(c, p, f)
	local v
	if c then
		v = p
	else
		v = f
	end
	return v
end
print(choose(true, nil, "F"), choose(true, false, "F"), choose(false, "P", "F"), choose(true, "P", "F"))
--@ global_stays_a_global
local function set(a, b)
	flag = a
	if flag then
		flag = b
	end
end
local function read()
	return flag
end
set(1, 2)
print(read())
set(false, 3)
print(read())
--@ if_expression_gives_one_value
local function two()
	return 1, 2
end
local function pick(c)
	return if c then two() else 0
end
print(select("#", pick(true)), select("#", pick(false)))
print((pick(true)))
--@ ipairs_index_given_a_string
local function run()
	local list = { 9, 10 }
	local seen = {}
	for i, v in ipairs(list) do
		for j, w in ipairs(list) do
			i, j = "9", "10"
			local r
			if i < j then
				r = i
			else
				r = j
			end
			seen[#seen + 1] = r .. ":" .. type(r) .. ":" .. v + w
		end
	end
	return table.concat(seen, " ")
end
print(run())
--@ loop_local_seen_by_a_closure
local out = {}
for i = 1, 3 do
	local v
	local function peek()
		return v
	end
	v = i
	if v then
		v = peek()
	end
	out[i] = v
end
print(out[1], out[2], out[3])
--@ loop_tails_with_arm_locals
local items = { 3, -1, 4 }
local total = 0
for i = 1, #items do
	local label = "outer"
	if items[i] > 0 then
		local label = "inner" .. i
		total = total + items[i]
		print(label)
	else
		total = total - 1
		print(label)
	end
end
print(total)
--@ missing_method_error_stays
local function use(c, t)
	local v
	if c then
		v = t.field
	else
		v = "plain"
	end
	return v
end
print(pcall(use, false, nil))
print((pcall(use, true, nil)))
print(pcall(use, true, { field = false }))
--@ nested_call_keeps_its_return
local function work(c, a, b)
	if c then
		local v = a
		if not v then
			v = b
		end
		print("use", v)
		return
	end
	print("after")
end
work(true, nil, 2)
work(true, 1, 2)
work(false)
--@ number_guard_reads_the_hidden_local
local Box = {
	__mul = function()
		return "boxed"
	end,
}
local function f(c, seed)
	local x = 1
	print(x)
	do
		local x = x + 1
		if c then
			x = setmetatable({}, Box)
		end
		return 2 * x, seed
	end
end
print(f(true, "a"))
print(f(false, "b"))
--@ operands_keep_their_order
local log = {}
local function note(name, value)
	log[#log + 1] = name
	return value
end
local function run(a, b)
	local v = note("first", a)
	if not v then
		v = note("second", b)
	end
	note("use", v)
	return v
end
print(run(false, 1), run(2, 3))
print(table.concat(log, " "))
--@ repeated_guard_after_a_call
local open = true
local function close()
	open = false
end
local function run()
	if open then
		print("one")
		close()
	end
	if open then
		print("two")
	end
	if not open then
		print("closed")
	end
end
run()
--@ repeated_guard_with_a_hidden_name
local function run(n)
	local name = "outer"
	if n > 3 then
		local name = "inner" .. n
		print(name)
	end
	if n > 3 then
		print(name)
	end
	if not (3 < n) then
		print("small")
	end
end
run(5)
run(1)
--@ replaced_select_is_no_count
local answers = { "9", "10" }
local at = 0
function select()
	at = at + 1
	return answers[at]
end
local function f(...)
	local a = select("#", ...)
	local b = select("#", ...)
	local r
	if a < b then
		r = a
	else
		r = b
	end
	return r, type(r)
end
print(f(1))
--@ shared_tail_reads_a_new_local
local function run(c)
	local ok
	local note = "outer"
	if c then
		ok = true
		return ok, note
	end
	local note = "inner" .. tostring(c)
	ok = false
	return ok, note
end
print(run(true))
print(run(false))
--@ store_then_test_falls_through
local function pick(a, b)
	local v
	if a then
		v = b
	end
	if v then
		return v
	end
	return "none"
end
print(pick(true, "x"), pick(true, nil), pick(false, "x"))
--@ until_reads_the_body_local
local done = "outer"
local n = 0
repeat
	n = n + 1
	local done = n >= 3
	if done then
		print("last", n)
	else
		print("more", n)
	end
until done
print(n, done)
--@ upvalue_cache_or_chain
local cache
local builds = 0
local function build()
	builds = builds + 1
	cache = 0
	return 1
end
local function get()
	if not cache then
		cache = build()
	end
	return cache
end
print(get(), cache, get(), builds)
--@ upvalue_seen_by_the_operand
local value
local function probe()
	return value
end
local function run(seed)
	value = seed
	if value then
		value = probe()
	end
	return value
end
print(run("a"), run(false), run("b"))
