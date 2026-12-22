--@ captured_changed
-- expect: 13	34	21
local level = 1
local hooks = {
	bump = function()
		level += 10
	end,
}
local function read(n)
	local before = level
	hooks.bump()
	return before + level + n
end
local x = read(1)
local y = read(2)
print(x, y, level)
--@ captured_result
-- expect: value 8
-- expect: value 10
local value = 0
local hooks = {
	show = function()
		return "value " .. value
	end,
}
local function advance(n)
	local doubled = n * 2
	return doubled + value
end
local four, one = #"four", #"o"
value = advance(four)
print(hooks.show())
value = advance(one)
print(hooks.show())
--@ else_arm_constant
-- expect: 1	2	nil
local t = {}
local function put(list, n)
	if n == 1 then
		list.one = n
	else
		list.many = n
	end
end
put(t, 2)
put(t, 1)
print(t.one, t.many, t[1])
--@ error_level
-- expect: false	bad x
-- expect: 3
local function check(v)
	if type(v) ~= "number" then
		error("bad " .. v, 0)
	end
	return v + 1
end
local held = { "x", 2 }
print(pcall(function()
	local checked = check(held[1])
	return checked
end))
print(check(held[2]))
--@ lost_constant
-- expect: 1	2.25	-4.5
local function measure(r, list)
	local s = r * r
	list[#list + 1] = s
	return -s * 2
end
local list = {}
local out = measure(-1.5, list)
print(#list, list[1], out)
--@ neighbours
-- expect: 86	9	25
local seen = {}
local function f(x)
	local square = x * x
	table.insert(seen, square)
	return square
end
local three, five = #"abc", #"abcde"
local all = f(three) + f(five) * f(2) - 23
print(all, seen[1], seen[2])
--@ nested_capture
-- expect: 6	-3	24
local function scale(x)
	return x * 3 + 1
end
local function make(base)
	local offset = scale(base)
	return function(v)
		return scale(v) - offset
	end
end
local two, five = #"ab", #"abcde"
local first = make(two)
local second = make(five)
print(first(4), second(4), first(10))
--@ squared_sign
-- expect: neg	pos	9	16
local function mark(n, list)
	local side = if n < 0 then "neg" else "pos"
	list[side] = n * n
	return side
end
local t = {}
local first = mark(-3, t)
local second = mark(4, t)
print(first, second, t.neg, t.pos)
--@ twin_arms
-- expect: 4	7	11	2
local a, b = { n = 0 }, { n = 0 }
local up, down = 1, 12
local function pick(first, v)
	if first then
		a.n = v
	else
		b.n = v
	end
end
local function move(rises, by)
	if rises then
		up += by
	else
		down -= by
	end
end
pick(false, 7)
pick(true, 4)
move(false, 10)
move(true, 10)
print(a.n, b.n, up, down)
--@ two_new_upvalues
-- expect: 411	7
-- expect: 205	3
local function half(x)
	return x / 2 - 1
end
local function twice(x)
	return x * 2 + 3
end
local function both(x, y)
	local a = half(x)
	local b = twice(y)
	return a * 100 + b, b - a
end
local run = { both }
print(run[1](10, 4))
print(run[1](6, 1))
--@ unrolled_order
-- expect: 60	30	140	-50
local function total(count, list)
	local sum = 0
	for index = 1, count do
		sum += list[index]
	end
	return sum
end
local function weigh(count, list)
	local sum = 0
	for index = 1, count do
		sum += list[index] * index
	end
	return sum
end
local function drop(count, list)
	local rest = 10
	for index = 1, count do
		rest -= list[index]
	end
	return rest
end
local list = { 10, 20, 30, 40 }
local a = total(3, list)
local b = total(2, list)
local c = weigh(3, list)
local d = drop(3, list)
print(a, b, c, d)
