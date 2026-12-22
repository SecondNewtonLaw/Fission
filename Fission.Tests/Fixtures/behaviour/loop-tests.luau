--@ and
local n = 0
local y = setmetatable({}, { __index = function(_, k) print("index", type(k)) return { [1] = 1, get = function() return 3 end } end })
local s = setmetatable({}, { __len = function() print("len") return n end, __div = function(a, b) print("div") return n > 3 end })
local function g(k) print("g", k, n) return n >= k end
local box = setmetatable({}, { __index = function(_, k) print("box", type(k)) return 2 end })
local v
repeat
    n += 1
    v = function(p) print("v", p) return { n } end
until g(3) and #v("x") / box[function() v = nil end] >= 0.5
print(n, v(1)[1])
--@ choice
local n = 0
local y = setmetatable({}, { __index = function(_, k) print("index", type(k)) return { [1] = 1, get = function() return 3 end } end })
local s = setmetatable({}, { __len = function() print("len") return n end, __div = function(a, b) print("div") return n > 3 end })
local function g(k) print("g", k, n) return n >= k end
local box = setmetatable({}, { __index = function(_, k) print("box", type(k)) return 2 end })
local v
repeat
    n += 1
    v = function(p) print("v", p) return { n, 2 } end
until (if n % 2 == 0 then #v("x") / box[function() v = nil end] < 0.5 else #v("y") / box[function() v = 1 end] >= n) or n > 7
print(n, v(1)[1])
--@ fn1
local n = 0
local t = setmetatable({}, { __index = function(_, k) print("t", k) return n > 2 end })
repeat
    n += 1
    if t.a then
        break
    end
until function() end
print(n)
repeat
    n += 1
    print(n)
    if n == 5 then continue end
    if (if t.field then n % 2 == 0 else t.c) then
        break
    end
until not function() return n end or n > 9
print(n)
--@ fn2
local function f(p)
    return false, p
end
if ... == nil then
    f = f or 1
    f = tostring(f) .. "x"
    print(#f > 1)
end
print(type(f))
local function g(p)
    return p
end
local ok, message = pcall(function(c)
    local function h(p) return p end
    if c then
        h ..= "x"
    end
    return h
end, true)
print(ok, (string.gsub(tostring(message), "^.-:%d+: ", "")))
print(select(2, pcall(function(c)
    local function h(p) return p end
    if c then
        h = c
        h += 4
        h *= 2
    end
    return h
end, 3)), g(2))
--@ i1
local n = 0
local function g(k) print("g", k, n) return n >= k end
local function h() print("h", n) return n end
local function sq(f) local b = f() return b * b end
repeat
    n += 1
until g(9) or sq(h) > 20
print(n)
--@ i2
local n = 0
local function g(k) print("g", k, n) return n >= k end
local function h() print("h", n) return n end
local function sq(f) local b = f() return b * b end
repeat
    n += 1
until g(3) and sq(h) > 20 and g(6) and sq(h) > 50
print(n)
--@ i3
local n = 0
local function g(k) print("g", k, n) return n >= k end
local function h() print("h", n) return n end
local function sq(f) local b = f() return b * b end
repeat
    n += 1
until g(9) or sq(h) == 2 or g(7) and (sq(h) > 20 or g(2)) and sq(h) > 63
print(n)
--@ i4
local n = 0
local function g(k) print("g", k, n) return n >= k end
local function h() print("h", n) return n end
local function sq(f) local b = f() return b * b end
for i = 1, 3 do
n = 0
repeat
    n += 1
    local q = n
until if q % 2 == 0 then sq(h) > 10 else sq(h) < 0 or q > 8
print(n)
end
--@ i5
local n = 0
local function g(k) print("g", k, n) return n >= k end
local function h() print("h", n) return n end
local function sq(f) local b = f() return b * b end
local k = 0
while g(0) and sq(h) < 30 or k == 0 do
    n += 1
    if n > 5 then k = 1 end
end
print(n)
--@ i6
local n = 0
local function g(k) print("g", k, n) return n >= k end
local function h() print("h", n) return n end
local function sq(f) local b = f() return b * b end
local fs = {}
repeat
    n += 1
    local q = n
    fs[n] = function() q += 1 return q end
until not (sq(h) < 30 or g(6) and not (sq(fs[n]) > 60))
print(n, fs[1](), fs[2]())
--@ mix
local n = 0
local y = setmetatable({}, { __index = function(_, k) print("index", type(k)) return { [1] = 1, get = function() return 3 end } end })
local s = setmetatable({}, { __len = function() print("len") return n end, __div = function(a, b) print("div") return n > 3 end })
local function g(k) print("g", k, n) return n >= k end
local box = setmetatable({}, { __index = function(_, k) print("box", type(k)) return 2 end })
local v
local out = {}
repeat
    n += 1
    v = function(p) print("v", p) return { n, 2 } end
    if n == 2 then continue end
    table.insert(out, v)
until not (g(5) or (n > 2 and #v("x") / box[function() v = nil end] > 0.5)) and n > 1 or #v("z") * box[function() return v end] == n
print(n, #out, v(1)[1])
--@ nest
local n = 0
local y = setmetatable({}, { __index = function(_, k) print("index", type(k)) return { [1] = 1, get = function() return 3 end } end })
local s = setmetatable({}, { __len = function() print("len") return n end, __div = function(a, b) print("div") return n > 3 end })
local function g(k) print("g", k, n) return n >= k end
local box = setmetatable({}, { __index = function(_, k) print("box", type(k)) return 2 end })
local v
for i = 1, 3 do
    n = 0
    repeat
        n += 1
        v = function(p) print("v", p, i) return { n, i } end
        for j = 1, 2 do
            if j == n then break end
        end
    until g(3 + i) and (#v("x") / box[function() v = nil end] > 5 or #v("w") - box[function() v = i end] == 0)
    print(n, v(i)[1])
end
--@ or
local n = 0
local y = setmetatable({}, { __index = function(_, k) print("index", type(k)) return { [1] = 1, get = function() return 3 end } end })
local s = setmetatable({}, { __len = function() print("len") return n end, __div = function(a, b) print("div") return n > 3 end })
local function g(k) print("g", k, n) return n >= k end
local box = setmetatable({}, { __index = function(_, k) print("box", type(k)) return 2 end })
local v
repeat
    n += 1
    v = function(p) print("v", p) return { n } end
    if g(9) then
        break
    end
until #v("p") / (box[function() v(false) end]) >= 0.5 and n > 3
print(n, v(1)[1])
--@ orr
local n = 0
local y = setmetatable({}, { __index = function(_, k) print("index", type(k)) return { [1] = 1, get = function() return 3 end } end })
local s = setmetatable({}, { __len = function() print("len") return n end, __div = function(a, b) print("div") return n > 3 end })
local function g(k) print("g", k, n) return n >= k end
local box = setmetatable({}, { __index = function(_, k) print("box", type(k)) return 2 end })
local v
repeat
    n += 1
    v = function(p) print("v", p) return { n, 2 } end
until g(6) or #v("x") / box[function() v = nil end] < 0.5 or g(4) or #v("y") / box[function() v = 1 end] >= 5
print(n, v(1)[1])
