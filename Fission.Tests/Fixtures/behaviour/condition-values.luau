--@ values-with-calls-in-conditions
local lib = { pick = function(a, b) return b or a end, own = function(self, v) return self.pick(v) end }
function lib.swap(v)
	lib.pick = function(a, b) print("swapped", a, b) return a end
	return v
end
local function note(v) print("note", v) return v end
local function pick(v) return v end
local function run0(op, n, x)
	if op == 1 or (op == n and (if x > 2 then x else n) > 3) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run1(op, n, x)
	if op == 1 or (op == n and (if x > 2 then note(x) else n) > 3) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run2(op, n, x)
	if op == 1 or (op == n and (if x > 2 then note(x) else note(n)) > 3) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run3(op, n, x)
	if op == 1 or (op == n and (if x > 2 then x else n + 1) > 3) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run4(op, n, x)
	if op == 1 or (op == n and (if x > 2 then x else note(n) + 1) > 3) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run5(op, n, x)
	if op == 1 or (op == n and (if x > 2 then note(x) else note(n))) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run6(op, n, x)
	if op == n and (if x > 2 then note(x) else note(n)) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run7(op, n, x)
	if op == n or (if x > 2 then note(x) else note(n)) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run8(op, n, x)
	if op == n or (if x > 2 then note(x) else note(n) + 1) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run9(op, n, x)
	if op == n or (if x > 2 then x else note(n + 1)) == 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run10(op, n, x)
	if op == n and note(x > 2 and x or n) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run11(op, n, x)
	if op == 1 or op == n and note(x > 2 and x or n) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run12(op, n, x)
	if op == 1 or op == n and note(x > 2 and x or n) > 3 and note(n) > 1 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run13(op, n, x)
	if op == 1 or op == n and (x > 2 and x or n) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run14(op, n, x)
	if op == 1 or op == n and (note(x) or n) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run15(op, n, x)
	if op == 1 or op == n and (function() return x end)() > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run16(op, n, x)
	if op == 1 or op == n and #{x, n} > 1 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run17(op, n, x)
	if op == 1 or op == n and (x and note(x) or n) > op then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run18(op, n, x)
	if op == 1 or op == n and note(x > 2 and note(x) or x) > 3 and note(n) > 0 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run19(op, n, x)
	if op == 1 or op == n and note(x > 2 and note(x) or x) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run20(op, n, x)
	if op == n and note(x > 2 and note(x) or x) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run21(op, n, x)
	if op == 1 or op == n and note(if x > 2 then note(x) else x) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run22(op, n, x)
	if op == 1 or op == n and (x > 2 and note(x) or x) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run23(op, n, x)
	if op == 1 or op == n and note(x > 2 and note(x)) and n then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run24(op, n, x)
	if op == 1 or op == n and (x > 2 and note(x)) == n then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run25(op, n, x)
	if op == 1 or op == n and (x or note(x)) == n then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run26(op, n, x)
	if op == 1 or op == n and (if x > 2 then (if n > 1 then note(x) else note(n)) else note(op)) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run27(op, n, x)
	if op == 1 or op == n and (if x > 2 and note(x) > 2 then note(x) else note(op)) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run28(op, n, x)
	if op == 1 or op == n and (note(x) > 2) == (note(op) > 2) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run29(op, n, x)
	if op == 1 or op == n and (note(x) and note(n)) == (note(op) or n) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run30(op, n, x)
	if op == 1 or op == n and not (if x > 2 then note(x) else note(op)) then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run31(op, n, x)
	if op == 1 or op == n and note((if x > 2 then note(x) else note(op)) + 1) > 3 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run32(op, n, x)
	if op == 1 or op == n and ("x"):rep(if x > 2 then note(x) else 1) == "x" then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run33(op, n, x)
	if op == 1 or op == n and `{if x > 2 then note(x) else 1}` == "x" then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run34(op, n, x)
	if op == 1 or op == n and pick(x > 3 and note(x) or x) > 2 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run35(op, n, x)
	if op == 1 or op == n and lib.pick(n, x > 3 and note(x) or x) > 2 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run36(op, n, x)
	if op == 1 or op == n and lib:own(if x > 3 then note(x) else n) > 2 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run37(op, n, x)
	if op == 1 or op == n and lib.pick(note(n), if x > 3 then lib.swap(x) else n) > 2 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
local function run38(op, n, x)
	if op == 1 or op == n and pick(n) + (if x > 3 then note(x) else n) > 7 then
		print("arm", op)
	elseif op == 2 then
		print("two", x)
	else
		print("other", n)
	end
	return x
end
for _, run in { run0, run1, run2, run3, run4, run5, run6, run7, run8, run9, run10, run11, run12, run13, run14, run15, run16, run17, run18, run19, run20, run21, run22, run23, run24, run25, run26, run27, run28, run29, run30, run31, run32, run33, run34, run35, run36, run37, run38 } do
	for x = 1, 5 do
		print(pcall(run, 1, 2, x), pcall(run, 2, 2, x), pcall(run, 4, 2, x), pcall(run, 2, 4, x))
	end
end
