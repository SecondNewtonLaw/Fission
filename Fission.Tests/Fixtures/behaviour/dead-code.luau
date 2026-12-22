--@ booleans_compared
--!optimize 0
local on = true
local off = false
local same = on == off
print(same, on ~= off, on == true)
--@ captured_counter_in_loop
local count = 0
local steps = {
    function()
        count += 10
    end,
}
while true do
    count += 1
    if count >= 3 then
        break
    end
    steps[1]()
end
print(count)
--@ captured_local_set_by_step
local value
local steps = {
    function()
        value = (value or 0) + 1
    end,
}
for _ = 1, 3 do
    steps[1]()
end
if value then
    print("set", value)
else
    print("unset")
end
--@ chosen_call_gives_one_value
--!optimize 0
local function two()
    return 1, 2
end
local on = true
local t = { if on then two() else 0 }
print(#t)
print(if on then two() else 0)
--@ field_named_like_loop_variable
local out = {}
for i = 1, 1 do
    out[#out + 1] = { i = i, after = i + 1 }
end
for _, entry in out do
    print(entry.i, entry.after)
end
--@ function_statement_into_table
local handlers = {
    run = function()
        return "old"
    end,
}
print(handlers.run())
function handlers.run()
    return "new"
end
print(handlers.run())
--@ function_statement_replaces_value
local pick = nil
local function choose()
    return pick
end
function pick()
    return "picked"
end
if pick == nil then
    print("none")
else
    print(choose()())
end
--@ function_statement_writes_local
local handler
function handler()
    return 1
end
print(rawget(getfenv(), "handler"), handler())
--@ local_function_hides_constant
--!optimize 0
local limit = 3
print(limit)
do
    local function limit()
        return 4
    end
    if limit == 3 then
        print("outer")
    else
        print("inner", limit())
    end
end
print(limit)
--@ local_read_by_kept_call
--!optimize 0
local seen = 0
local function check(x)
    seen += x
    return true
end
local amount = 4
if check(amount) and false then
    print("never")
end
print(seen)
--@ method_call_in_test
local class Counter
    public n
    function bump(self)
        self.n = self.n + 1
        return self.n
    end
end
local c = Counter({ n = 0 })
if c:bump() > 10 then
    print("big")
end
print(c.n)
if c:bump() == 2 then
    print("second", c.n)
end
--@ method_self_hides_local
local self = { n = 1 }
local object = { n = 2 }
function object:read()
    if self.n == 1 then
        return "outer"
    end
    return "inner"
end
print(object:read(), self.n)
--@ redeclared_by_call
--!optimize 0
local x = 5
print(x)
local x = math.floor(tonumber("7"))
local y = x + 1
print(y, y)
--@ repeat_test_reads_changed_table
local state = { done = false, hits = 0 }
repeat
    state.hits += 1
    state.done = state.hits >= 3
until state.done
print(state.hits)
--@ table_changed_by_stored_closure
local box = { n = 1 }
local steps = {
    function()
        box.n = 5
    end,
}
steps[1]()
if box.n == 1 then
    print("kept")
else
    print("changed", box.n)
end
--@ unusable_table_keys
--!optimize 0
local missing = nil
local nan = 0 / 0
print((pcall(function()
    local t = { [missing] = 1 }
end)))
print((pcall(function()
    local t = { [nan] = 1 }
end)))
