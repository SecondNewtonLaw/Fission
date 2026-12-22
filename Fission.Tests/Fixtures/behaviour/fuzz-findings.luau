--@ c_a1
local function mk()
  local s = 1
  local mt = setmetatable({}, {__index=function() s = 3 return 0 end})
  while s ~= 0 do
    if s == 1 then s = 2; local _ = mt.x
    elseif s == 2 then print("two"); s = 0
    elseif s == 3 then print("three"); s = 0
    end
  end
end
mk()
--@ c_b2
local function f(a)
  local flag = a > 2
  repeat
    flag = a ~= 4
  until a % 3 == 1
  return flag
end
print(f(1))
--@ c_b8
local function f(a)
  local flag = a > 2
  repeat
    flag = a ~= 4
    a += 1
  until a % 3 == 1
  return flag
end
print(f(1))
--@ c_c5
local function f(a)
  for i = 1, 2 do
    local w = 0
    while true do
      w += 1
      if w > 2 then break end
      if false then
        return 1
      end
    end
    print("in", w)
  end
end
f(0)
--@ c_c9
local function f(a, n)
  for i = 1, 2 do
    local w = 0
    while w < 100 do
      w += 1
      if w > n then break end
      if false then
        return 1
      end
    end
    print("in", w)
  end
end
f(false, 2)
--@ c_e2
local function f(a)
  local x = a > 2
  repeat
    x = a * 10
    a += 1
  until a % 3 == 1
  return x
end
print(f(1))
--@ c_f5
local function f(a, p)
  local x = a > 2
  while true do
    x = a * 10
    a += 1
    if a % 3 == 1 then break end
  end
  return x
end
print(f(1))
--@ c_gen197.m
local function f(a, b)
  if not (a >= 3) then
    local w6 = 0
    while true do
      w6 += 1
      if w6 > 2 then break end
      if false then
        t += 1 break
      end
    end
  end
  local w8 = 0
end
print(f(4, 5))
print(f(0, 7))
--@ c_gen240
local function f(a, b)
  local t = 0
  local flag = a > 2
  if a == 4 then
    flag = not flag
  else
    flag = flag
    t += t
    local l1 = t + 0
    print(l1)
  end
  local w2 = 0
  while true do
    w2 += 1
    if w2 > 3 then break end
    if not flag then
      if not (a >= 1) then
        print("p3", b, t)
        local l4 = t + 2
        print(l4)
      else
        flag = not flag
        if t < 5 then t += 3 else t -= 1 end
      end
      t += w2
      if a > 0 then
        return t, "r5"
      end
    end
    for i6 = 1, 3 do
      local w7 = 0
      while true do
        w7 += 1
        if w7 > 2 then break end
        if t % 4 == 1 then t += 3 else t -= 1 end
        print("p8", b, t)
      end
      for i9 = 1, 3, 0.5 do
        t += i6
        print("p10", i6, t)
      end
      break
    end
  end
  local w11 = 0
  while true do
    w11 += 1
    if w11 > 1 then break end
    t += b
    flag = a > 4 and t % 2 == 0
    flag = not flag
  end
  if not (a >= 4) then
    t += b
    local w12 = 0
    while true do
      w12 += 1
      if w12 > 1 then break end
      flag = w12 ~= 0
      if not (a >= 0) then t += 2 else t -= 1 end
      if t > 3 and t % 2 == 0 then t += 3 else t -= 1 end
    end
    if b == 2 then
      if true then
        return t, "r13"
      end
      if a ~= 0 then t += 3 else t -= 1 end
      if b % 4 == 1 then
        return t, "r14"
      end
    elseif false then
      flag = t ~= 3
      for i15 = 1, 3, 0.5 do
        if not flag then t += 2 else t -= 1 end
        t += i15
      end
      for i16 = 1, 3, 0.5 do
        t += t
        print("p17", t, t)
      end
    else
      local c18 = 0
      repeat
        c18 += 1
        t += c18
        if not flag then t += 1 else t -= 1 end
      until c18 >= 1 or t > 25
      local l19 = a + 1
      print(l19)
    end
  end
  return t, flag
end
print(f(1, 2))
print(f(3, 0))
print(f(4, 5))
print(f(0, 7))
--@ c_gen642
local function f(a, b)
  local t = 0
  local flag = a > 2
  for k1, v2 in pairs({5, 5, 4}) do
    local c3 = 0
    while c3 < 3 do
      c3 += 1
      for k4, v5 in pairs({2, 4, 5}) do
        if not flag then t += 3 else t -= 1 end
        print("p6", t, t)
      end
      if true then
        return t, "r7"
      end
    end
    if t == 1 then
      t += 1 continue
    end
    local l9 = t + 3
    print(l9)
  end
  for i10 = 1, 3 do
    flag = true
    print("p11", b, t)
    flag = not flag
  end
  print("p12", b, t)
  if b % 4 == 1 then t += 1 else t -= 1 end
  return t, flag
end
print(f(1, 2))
print(f(3, 0))
print(f(4, 5))
print(f(0, 7))
--@ c_gen756
local function f(a, b)
  local t = 0
  local flag = a > 2
  local l1 = b + 2
  print(l1)
  if a < 4 then t += 2 else t -= 1 end
  if flag then
    flag = false
    local c2 = 0
    while c2 < 2 do
      c2 += 1
      flag = a % 2 == 1
      local l3 = b + 0
      print(l3)
      if a ~= 1 then
        if flag then t += 3 else t -= 1 end
        local l4 = b + 0
        print(l4)
      end
    end
    print("p5", t, t)
  elseif flag then
    if b > 5 then
      if flag then
        return t, "r6"
      end
      local c7 = 0
      repeat
        c7 += 1
        t += a
      until c7 >= 3
      if t % 3 == 1 then t += 1 else t -= 1 end
    elseif true then
      t += a
    elseif b > 1 and t % 2 == 0 then
      flag = not flag
      local c8 = 0
      repeat
        c8 += 1
        t += a
        t += t
      until c8 >= 1 or not flag
    else
      if a > 6 then
        return t, "r9"
      end
    end
  end
  local l10 = b + 3
  print(l10)
  local c11 = 0
  repeat
    c11 += 1
    t += c11
    for i12 = 2, 1 do
      if c11 % 4 == 1 then
        return t, "r13"
      end
      local c14 = 0
      while c14 < 4 do
        c14 += 1
        if c14 > 1 and t % 2 == 0 then t += 1 else t -= 1 end
        print("p15", c14, t)
      end
      print("p16", a, t)
    end
    flag = t ~= 4
  until c11 >= 1 or b % 3 == 1
  return t, flag
end
print(f(1, 2))
print(f(3, 0))
print(f(4, 5))
print(f(0, 7))
--@ c_h3
local function f(a)
  local t = 0
  local flag = a > 2
  for k, v in pairs({5, 5, 4}) do
    for k2, u in pairs({2, 4, 5}) do
      if not flag then t += 3 else t -= 1 end
    end
  end
  for i = 1, 3 do
    flag = true
    flag = not flag
  end
  return t, flag
end
print(f(0))
--@ c_h7
local function f(a)
  local t = 0
  local flag = a > 2
  for k, v in pairs({5}) do
    for k2, u in pairs({2}) do
      if not flag then t += 3 else t -= 1 end
    end
  end
  flag = true
  flag = not flag
  flag = true
  flag = not flag
  return t, flag
end
print(f(0))
--@ c_j2
local function f(a)
  local flag = a > 2
  for k, v in pairs({5}) do
    for k2, u in pairs({2}) do
      print(flag)
    end
  end
  flag = print
  return flag == nil
end
print(f(0))
--@ c_l2
local function f(...)
  local x, c = 1, 0
  local acc = {}
  local state = "s24"
  while true do
    if state == "end" then break end
    c += 1
    if state == "s53" then
    elseif state == "s24" then
      for i = 1, 2 do x += i end
      if c > 11 then return "early", x end
      if c % 3 == 0 then state = "s53" elseif c > 8 then state = "end" else state = "s12" end
    elseif state == "s59" then
      for i = 1, 2 do x += i end
      if c > 2 then state = "end" else state = "s24" end
    elseif state == "s12" then
      acc[#acc+1] = x
      state = "s59"
    end
  end
  for _, v in ipairs(acc) do if type(v) == "function" then print(v()) else print(v) end end
  return x, c
end
print(f(1, 2))
print(f())
print(f(3, 4, 5, 6))
--@ c_m2
local function f()
  local c = 0
  local acc = {}
  local state = "a"
  while true do
    if state == "z" then break end
    c += 1
    if state == "b" then
    elseif state == "a" then
      if c % 3 == 0 then state = "b" elseif c > 8 then state = "z" else state = "d" end
    elseif state == "c" then
      if c > 2 then state = "z" else state = "a" end
    elseif state == "d" then
      acc[#acc+1] = c
      state = "c"
    end
  end
  for _, v in ipairs(acc) do if v > 1 then print(v) else print(-v) end end
end
f()
--@ c_m7
local function f()
  local c = 0
  local acc = {}
  local state = "a"
  while true do
    if state == "z" then break end
    c += 1
    if state == "b" then
    elseif state == "a" then
      if c % 3 == 0 then state = "b" elseif c > 8 then state = "z" else state = "d" end
    elseif state == "c" then
      if c > 2 then state = "z" else state = "a" end
    elseif state == "d" then
      acc[#acc+1] = c
      state = "c"
    end
  end
  for _, v in ipairs(acc) do
    if v > 1 then
      print(v)
    else
      print(-v)
    end
  end
end
f()
--@ c_m9
local function f()
  local c = 0
  local acc = {}
  local state = "a"
  while true do
    if state == "z" then break end
    c += 1
    if state == "b" then
      print("b") state = "z"
    elseif state == "a" then
      if c % 3 == 0 then state = "b" elseif c > 8 then state = "z" else state = "d" end
    elseif state == "c" then
      if c > 2 then state = "z" else state = "a" end
    elseif state == "d" then
      acc[#acc+1] = c
      state = "c"
    end
  end
  for _, v in ipairs(acc) do
    if v > 1 then
      print(v)
    else
      print(-v)
    end
  end
end
f()
--@ c_m_gen361
local function f(a, b)
  local c1 = 0
  repeat
    if a ~= 4 then
      print("j2") break
    end
      if a > 4 then
        return t, "r4"
      end
  until c1 >= 2 or not flag
  local w25 = 0
  while true do
    w25 += 1
    if w25 > 3 then break end
  end
end
print(f(1, 2))
print(f(3, 0))
print(f(4, 5))
print(f(0, 7))
--@ c_m_gen487
local function f(a, b)
  for k17, v18 in ipairs({2, 3, 3}) do
    local w21 = 0
    while true do
      w21 += 1
      if w21 > 2 then break end
      if false then
        return t, "r22"
      end
    end
  end
  return t, flag
end
print(f(1, 2))
print(f(3, 0))
print(f(4, 5))
print(f(0, 7))
--@ c_q1
local function f(a, flag)
  repeat
    if a ~= 4 then
      print("j") break
    end
    if a > 4 then
      return "r"
    end
  until not flag
  local w = 0
  while true do
    w += 1
    if w > 3 then break end
  end
  print("end", w)
end
f(1)
f(4)
--@ c_r1
local function f(a, b)
  if b > 2 then
    local c = 0
    repeat
      c += 1
      if c % 2 == 0 then
        print("j2") break
      end
    until c >= 4 or a < 0
  elseif not a then
  end
  local z = 0
  print("end")
end
f(0, 7)
f(0, 1)
--@ c_s5
local function f(n)
  local w = 0
  while true do
    w += 1
    if w > 2 then break end
    for i = 1, 3 do
      for j = 1, n do
        print("p", w, i, j)
      end
      break
    end
  end
end
f(2)
--@ c_s7
local function f(n)
  local w = 0
  while w < 2 do
    w += 1
    for i = 1, 3 do
      for j = 1, n do
        print("p", w, i, j)
      end
      break
    end
  end
  print("end")
end
f(2)
--@ cf1
local function f(c)
	local done
	if c then
		done = true
	else
		print("e")
		done = false
	end
	return 5, done and 1 or 2
end
print(f(true))
print(f(false))
local function g(c, d)
	local done
	if c then
		done = true
	elseif d then
		print("d")
		done = false
	else
		done = nil
	end
	return "a", "b", done and 1 or 2
end
print(g(true, true))
print(g(false, true))
print(g(false, false))
local function h(c, t)
	local done = false
	while t[1] do
		if c == t[1] then
			done = true
			break
		end
		table.remove(t, 1)
	end
	return 7, 8, if done then 1 else 2
end
print(h(3, { 1, 2, 3 }))
print(h(9, { 1, 2, 3 }))
--@ hl4751
local total, log, list = 0, {}, {}
local function h1(p0)
  local q = #tostring(p0)
  return q * q + p0
end
local function h2(p0)
  return p0 ~= 4 and 5 or 6
end
local function h3(p0, p1)
  return p1 ~= 3
end
local function h4(p0, p1, p2)
  if p1 ~= 0 then return p2 - p2 end
  return p0 - p2
end
local function h5(p0, p1)
  return #tostring(p0)
end
local function f0(a, b)
  local t6 = { h4(5, #tostring(a), #tostring(b)), k = h2(b), h3(8, math.max(b, 6)) }
  print(t6[1], t6.k, t6[2])
  print(h4(a, b * 3, #tostring(b)), 2)
  total += h4(math.max(a, 6), a, b - b)
  print("m7", h2(a + 4) + h4(5, b * 2, a - b))
  return total
end
print(f0(5, 5))
print(f0(6, 7))
print(f0(0, 7))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ hl5868
local total, log, list = 0, {}, {}
local function h1(p0)
  return #tostring(p0)
end
local function h2(p0)
  return p0 <= p0 and #tostring(p0) or p0 * 2
end
local function h3(p0, p1, p2)
  print("in", p2 - p0)
  return 7, p0 - p1
end
local function h4(p0, p1, p2)
  return p1 ~= 3 and p0 * 2 or p0 * 2
end
local function f0(a, b)
  list[h4(math.max(a, 2), b % 3, b - b)] = h2(a)
  local x5 = b - b
  print("m6", h4(a % 2, a % 2, b - a) + b + 4)
  return total
end
print(f0(5, 5))
print(f0(2, 6))
print(f0(4, 9))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ i1
local total = 0
local function f0(a, b)
  local c6 = 0
  repeat
    c6 += 1
    do
      local p2 = math.max(b, 1)
      if p2 % 4 == 0 then else
      total += #tostring(p2) end
    end
    do
      local p2 = c6 + 4
      if p2 % 4 == 0 then else
      total += #tostring(p2) end
    end
  until c6 > 2
end
print(f0(0, 7))
print(total)
--@ i6
local total = 0
local function f0(a, b)
  repeat
    a += 1
    local p2 = math.max(b, 1)
    if p2 % 4 ~= 0 then total += #tostring(p2) end
    local p3 = a + 4
    if p3 % 4 ~= 0 then total += #tostring(p3) end
  until a > 2
end
f0(1, 7)
print(total)
--@ k1x
local function f(a, b)
  local flag = a > 2
  for i1 = 1, 3 do
    flag = false
  end
  local c2 = 0
  repeat
    c2 += 1
    flag = false
  until c2 >= 1
  return flag, a
end
print(f(4, 5))
--@ min_gen154496
local function f(a, b)
  if b == 4 then
    for i4 = 1, 3, 0.5 do
        continue
    end
  else
    print(l6)
  end
  local c7 = 0
  repeat
    c7 += 1
  until c7 >= 2
end
print(f(0, 7))
--@ min_gen160560
local function f(a, b)
  local t = 0
  for k1, v2 in ipairs({4, 1, 3}) do
    local c8 = 0
    while c8 < 1 do
      c8 += 1
      local c12 = 0
      while c12 < 4 do
        c12 += 1
        t += b
      end
      if v2 == 4 then
      end
    end
  end
  if t > 1 then
    return t, "r15"
  end
end
print(f(0, 7))
--@ min_gen41327
local function f(a, b)
  local t = 0
  local flag = a > 2
  for i2 = 1, 3 do
    local c6 = 0
    repeat
      c6 += 1
      if c6 == 0 then t += 1 else t -= 1 end
    until c6 >= 2 or a > 6 and t % 2 == 0
    break
  end
  return t, flag
end
print(f(0, 7))
--@ min_gen42402
local function f(a, b)
  local flag = a > 2
  for i1 = 1, 3 do
    flag = false
  end
  local c2 = 0
  repeat
    c2 += 1
    local c3 = 0
    while c3 < 3 do
      c3 += 1
      flag = c3 % 3 == 1
    end
  until c2 >= 1
  return t, flag
end
print(f(4, 5))
--@ min_gen53276
local function f(a, b)
  local t = 0
  local flag = a > 2
  for i7 = 1, 4, 2 do
    if a > 6 then t += 3 else t -= 1 end
    local c8 = 0
    repeat
      c8 += 1
      if t % 4 == 0 then
        return t, "r9"
      end
    until c8 >= 1
    break
  end
  return t, flag
end
print(f(0, 7))
--@ min_gen71395
local function f(a, b)
  local t = 0
  repeat
      if t == 4 then
      end
    if t ~= 1 then
      t += 1 break
    end
  until c1 >= 1
  for k7, v8 in pairs({5, 1, 2}) do
    for i9 = 1, 3, 0.5 do
      if a < 4 then
        return t, "r10"
      end
      break
    end
      print("p16", v15, t)
  end
    flag = t ~= 3
end
print(f(4, 5))
--@ min_hl101355
local total, log, list = 0, {}, {}
local function f0(a, b)
  print(7, math.max(b, 7))
  total += b * 2
  return total
end
print(f0(1, 4))
--@ min_hl106
local function h2(p0)
  local q = p0 - p0
  return q * q + p0
end
local function f0(a, b)
  print("m7", #tostring(a) + h2(7))
end
print(f0(8, 9))
--@ min_hl123331
local total, log, list = 0, {}, {}
local function f0(a, b)
  total -= b - a
  local t6 = { a * 2, k = 7, b * 3 < a - a }
  print(t6[1], t6.k, t6[2])
  return total
end
print(f0(6, 7))
--@ min_hl131
local function h2(p0, p1)
  local s = 0
  for i = 1, p0 % 4 do s += math.max(p0, 8) end
  return s
end
local function h3(p0)
  local q = p0
  return q * q + p0
end
local function f0(a, b)
  local c5 = 0
  repeat
    c5 += 1
  until c5 > 2 or h3(math.max(b, 5)) < h2(b - a, b * 3)
end
print(f0(8, 8))
--@ min_hl139
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  while p0 > 5 do p0 -= 3 end
end
local function f1(a, b)
  print(a == 3 and h2(b + 3, a + 4, b) or 7)
  list[5] = h1(8, math.max(a, 0), b + 1)
  return total
end
print(f1(0, 0))
print(f1(2, 0))
print(f1(4, 6))
--@ min_hl142625
local function h1(p0)
end
local function h2(p0)
  if p0 ~= 1 then return p0 * 2 elseif p0 ~= 5 then return 4 else return p0 * 2 end
end
local function h3(p0)
  if p0 > 5 then return p0 - p0 elseif p0 <= p0 then return math.max(p0, 5) else return p0 end
end
local function f1(a, b)
    if h1(4) then
      print(b == 2)
    end
    for i20 = 1, 2 do
      local t21 = { h2(i20 % 2), k = h2(math.max(b, 1)), h3(i20 % 3) <= h3(b - i20) }
    end
    for i32 = 1, 2 do
      if h2(b) <= h2(i32) then continue end
    end
end
print(f1(6, 9))
--@ min_hl143717
local total, log, list = 0, {}, {}
local function h1(p0)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  for i4 = 1, 3 do
    for i5 = 1, 3 do
      total -= h1(math.max(i4, 1))
    end
  end
end
print(f0(2, 5))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl1563
local function h1(p0, p1, p2)
  if p1 % 3 == 0 then return p0 + 2 elseif p0 == 4 then return 9 else return math.max(p1, 7) end
end
local function f1(a, b)
      print("m24", h1(7, b, b * 3) + b + 1)
end
print(f1(0, 1))
--@ min_hl157
local function h1(p0)
  local q = 0
  return q * q + p0
end
local function f0(a, b)
  print("m10", h1(8) + h1(5))
end
print(f0(0, 6))
--@ min_hl183
local function h2(p0, p1, p2)
  local s = 0
  for i = 1, p1 % 4 do s += p0 % 5 end
  return s
end
local function f0(a, b)
  local c15 = 0
  repeat
    c15 += 1
  until c15 > 2 or h2(math.max(a, 1), a + 2, #tostring(a)) >= h2(a % 5, a * 3, a % 4)
end
print(f0(2, 7))
--@ min_hl1845
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  local s = 0
  for i = 1, p1 % 4 do s += p1 - p2 end
  return s
end
local function f1(a, b)
  total -= h1(a + 2, a, #tostring(b))
  return total
end
print(f1(3, 2))
--@ min_hl1930
local function h1(p0, p1)
end
local function h3(p0)
  local s = 0
  for i = 1, p0 % 4 do s += p0 end
  return s
end
local function f0(a, b)
      print(h1(b % 4, 3) and h2(#tostring(c4), a * 2, math.max(b, 5)) or h3(2))
end
print(f0(3, 6))
--@ min_hl1931
local total, log, list = 0, {}, {}
local function h1(p0)
  local q = p0
  return q * q + p0
end
local function f0(a, b)
  total += h1(a * 2)
  return total
end
print(f0(3, 0))
--@ min_hl1977
local function h2(p0)
  local s = 0
  for i = 1, p0 % 4 do s += p0 end
  return s
end
local function h4(p0, p1)
  return #tostring(p0)
end
local function f0(a, b)
  print("m8", h4(a + 5, a % 2) + h2(b * 3))
  return total
end
print(f0(9, 4))
--@ min_hl204
local function h2(p0)
  local q = 7
  return q * q + p0
end
local function f1(a, b)
      print("m19", b + 5 + h2(9))
end
print(f1(6, 6))
--@ min_hl2110
local function h2(p0)
  local q = p0
  return q * q + p0
end
local function f1(a, b)
  print("m12", h2(a - a) + b % 3)
  return total
end
print(f1(7, 2))
--@ min_hl2123
local total, log, list = 0, {}, {}
local function h2(p0, p1, p2)
  local s = 0
  for i = 1, p2 % 4 do s += p2 - p0 end
  return s
end
local function f0(a, b)
  total -= h2(math.max(a, 6), a - a, a * 2)
  return total
end
print(f0(7, 0))
print(f0(2, 1))
--@ min_hl2132
local function h1(p0)
  local q = p0 - p0
  return q * q + p0
end
local function f1(a, b)
  print("m11", h1(b) + h1(b - b))
  return total
end
print(f1(4, 5))
--@ min_hl234
local total, log, list = 0, {}, {}
local function h1(p0, p1)
  return #tostring(p1)
end
local function f0(a, b)
  local t5 = { h1(a + 3, a * 2), k = h1(#tostring(a), #tostring(a)), b == 3 }
end
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl256
local total, log, list = 0, {}, {}
local function h4(p0, p1)
  return #tostring(p1)
end
local function f0(a, b)
  print("m15", h4(#tostring(a), a) + h2(2, b % 2, math.max(a, 9)))
end
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl288
local total, log, list = 0, {}, {}
local function h3(p0, p1)
  return p1 % 4 == 0 and p1 or math.max(p1, 5)
end
local function h4(p0, p1)
  return p1 % 2 == 0 and p1 - p0 or p1 % 2
end
local function f1(a, b)
      total -= h4(6, 8)
      total -= h3(v8, 7)
end
print(f1(8, 4))
print(f1(0, 3))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl4075
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  log[#log + 1] = p0
end
local function h2(p0, p1)
  log[#log + 1] = p0
end
local function f0(a, b)
  local t4 = { a - b, k = b + 1, 4 <= a + 5 }
  local c7 = 0
    local c8 = 0
      h1(math.max(c7, 4), a, math.max(c8, 4))
end
print(f0(7, 5))
--@ min_hl409
local function h4(p0, p1, p2)
  local s = 0
  for i = 1, p1 % 4 do s += p1 end
  return s
end
local function f1(a, b)
  print("m17", h4(b * 2, math.max(b, 7), b % 4) + h4(math.max(b, 8), a - a, a - a))
  return total
end
print(f1(8, 9))
--@ min_hl433
local total, log, list = 0, {}, {}
local function h3(p0)
  local s = 0
  for i = 1, p0 % 4 do s += p0 end
  return s
end
local function f1(a, b)
  for i17 = 1, 5 do
    total += h3(i17 + 5)
  end
end
print(f1(2, 0))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl4636
local function h1(p0, p1, p2)
  print("in", math.max(p0, 4))
end
local function f1(a, b)
    local x13, y14 = h1(0, #tostring(a), a * 3)
end
print(f1(4, 2))
--@ min_hl4657
local function h2(p0, p1)
  print("in", 9)
end
local function h3(p0)
  print("in", p0)
end
local function f0(a, b)
      local x6, y7 = h2(0, b - a)
end
print(f0(3, 5))
--@ min_hl4734
local function h1(p0, p1)
  print("in", p0)
  return p0, math.max(p0, 4)
end
local function f0(a, b)
    local x7, y8 = h1(9, 9)
end
print(f0(1, 0))
--@ min_hl50490
local total, log, list = 0, {}, {}
local function h1(p0, p1)
  return p0 <= p0 and math.max(p0, 9) or p1 - p0
end
local function f1(a, b)
  total -= h1(4, a + 2)
end
print(f1(5, 4))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl51376
local function h2(p0)
  if p0 % 2 == 1 then return math.max(p0, 5) elseif p0 ~= 0 then return p0 - p0 else return p0 + 3 end
end
local function f1(a, b)
  print("m6", h2(9) + h2(0))
end
print(f1(1, 0))
--@ min_hl51878
local function f0(a, b)
  print(7, math.max(a, 5))
  return total
end
print(f0(5, 0))
--@ min_hl5268
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  local c11 = 0
  while c11 < 3 do
    c11 += 1
    local c12 = 0
    repeat
      c12 += 1
      list[c12] = h1(math.max(c11, 8), a, c11 - c12)
    until c12 > 2 or h1(math.max(c11, 4), math.max(b, 7), math.max(b, 0)) <= h1(b - c11, b * 2, #tostring(c11))
  end
end
print(f0(2, 0))
--@ min_hl5565
local total, log, list = 0, {}, {}
local function h2(p0, p1, p2)
  if p2 % 4 == 0 then return end
  total += #tostring(p2)
end
local function f0(a, b)
  local c6 = 0
  repeat
    c6 += 1
    h2(8, math.max(a, 0), math.max(b, 1))
    h2(c6 * 3, 0, c6 + 4)
  until c6 > 2
end
print(f0(0, 7))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl575
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  return p0 ~= 5 and p2 % 5 or p2 - p0
end
local function f0(a, b)
  total -= h1(a * 2, b - a, a % 4)
  return total
end
print(f0(5, 7))
--@ min_hl585
local total, log, list = 0, {}, {}
  total += #tostring(p0)
local function h2(p0, p1, p2)
  return math.max(p2, 0), p0 + 4
end
local function f0(a, b)
  local x3, y4 = h2(math.max(b, 5), a * 2, 7)
  local x5, y6 = h2(y4, x3 - x3, x3)
  return total
end
print(f0(3, 9))
--@ min_hl61239
local total, log, list = 0, {}, {}
local function h2(p0, p1)
  if p0 == 0 then return #tostring(p0) elseif p1 == 3 then return p1 else return math.max(p0, 8) end
end
local function f1(a, b)
      total += h2(8, a * 3)
end
print(f1(6, 8))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl71477
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  if p2 > 2 then return p0 end
  return p2 - p0
end
local function f0(a, b)
  for _, v3 in ipairs({3, 8, 1}) do
    local x5 = h1(#tostring(b), #tostring(v3), b + 3)
      if h1(v3, #tostring(v3), x5 % 5) == x5 - a then break end
      print("m9", h1(math.max(a, 5), 9, x5 * 2) + h1(#tostring(v3), b + 4, v3 % 5))
  end
end
print(f0(2, 9))
local n = 0 for _ in list do n += 1 end print(n, #log, total)
--@ min_hl82107
local function f1(a, b)
  for _, v9 in ipairs({3, 8, 1}) do
    if b ~= 4 then break end
      total -= math.max(v9, 4)
  end
  return total
end
print(f1(0, 7))
--@ min_hl825
local function h4(p0, p1)
  local s = 0
  for i = 1, p0 % 4 do s += p0 - p1 end
  return s
end
local function f1(a, b)
  print("m19", h4(a - b, math.max(a, 0)) + h4(7, a - b))
end
print(f1(3, 7))
--@ min_hl876
local function h2(p0, p1)
end
local function f1(a, b)
  print("m13", 1 + b * 2)
  h2(0, math.max(b, 9))
  return total
end
print(f1(9, 7))
--@ min_hl91499
local total, log, list = 0, {}, {}
local function h1(p0)
  if p0 == 3 then return end
  total += p0 + 4
end
local function f0(a, b)
  h1(a - a)
  return total
end
print(f0(4, 4))
print(f0(6, 0))
--@ min_hl92345
local total, log, list = 0, {}, {}
local function f0(a, b)
  total -= b - a
  for _, v5 in ipairs({3, 8, 1}) do
  end
  return total
end
print(f0(1, 2))
--@ r_lp2
local function ds(n)
	local t = 0
	local m = 0
	while m < n do
		m += 1
		t += m
	end
	return t
end
local function b(c) return ds(c + 1) end
local function a(c) return ds(c) % 2 == 0 end
print(b(40), a(3))
--@ r_m1
local function ds(n)
	local t = 0
	while t < n do
		t += 3
	end
	return t
end
local function a(c) return ds(c) % 2 == 0 end
print(a(4))
--@ r_m2
local function ds(n)
	return n * 2
end
local function a(c) return ds(c) % 2 == 0 end
local x = tonumber("4")
print(a(x))
--@ r_m6
local function g(c) return c % 2 end
local function h(c) return g(c) == 0 end
local x = tonumber("4")
print(h(x))
--@ scope_t5
local list = {}
local function h1(p0, p1)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  local c11 = 0
  while c11 < 3 do
    c11 += 1
    local c12 = 0
    repeat
      c12 += 1
      list[c12] = h1(c11 + 8, c11 - c12)
    until c12 > 2 or h1(c11 + 4, b+7) <= h1(b, 2)
  end
end
print(f0(2, 0))
--@ scope_t6
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  local c11 = 0
  while c11 < 3 do
    c11 += 1
    local c12 = 0
    repeat
      c12 += 1
      list[c12] = h1(c11 + 8, a, c11 - c12)
    until c12 > 2 or h1(c11+4, math.max(b, 7), math.max(b, 0)) <= h1(b - c11, b * 2, #tostring(c11))
  end
end
print(f0(2, 0))
--@ scope_t7
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  local c11 = 0
  while c11 < 3 do
    c11 += 1
    local c12 = 0
    repeat
      c12 += 1
      list[c12] = h1(math.max(c11, 8), a, c11 - c12)
    until c12 > 2 or h1(math.max(c11, 4), b+7, b+9) <= h1(b - c11, b * 2, #tostring(c11))
  end
end
print(f0(2, 0))
--@ scope_t8
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  local c11 = 0
  while c11 < 3 do
    c11 += 1
    local c12 = 0
    repeat
      c12 += 1
      list[c12] = h1(math.max(c11, 8), a, c11 - c12)
    until c12 > 2 or h1(math.max(c11, 4), math.max(b, 7)) <= h1(b - c11, b * 2)
  end
end
print(f0(2, 0))
--@ scope_t9
local total, log, list = 0, {}, {}
local function h1(p0, p1, p2)
  while p0 > 5 do p0 -= 3 end
  return p0
end
local function f0(a, b)
  local c11 = 0
  while c11 < 3 do
    c11 += 1
    local c12 = 0
    repeat
      c12 += 1
      list[c12] = h1(math.max(c11, 8), a, c11 - c12)
    until c12 > 2 or h1(math.max(c11, 4), math.max(b, 7), math.max(b, 0)) <= h1(b - c11, b * 2)
  end
end
print(f0(2, 0))
--@ tf_c
local function h1(p0)
end
local function h2(p0)
  if p0 ~= 1 then return p0 * 2 elseif p0 ~= 5 then return 4 else return p0 * 2 end
end
local function h3(p0)
  if p0 > 5 then return p0 - p0 elseif p0 <= p0 then return math.max(p0, 5) else return p0 end
end
local function f1(a, b)
    if h1(4) then
      print(b == 2)
    end
    for i20 = 1, 2 do
      local t21 = { h2(i20 % 2), k = h2(math.max(b, 1)), h3(i20 % 3) <= h3(b - i20) }
    end
    for i32 = 1, 2 do
      if h2(b) <= 4 then continue end
    end
end
print(f1(6, 9))
--@ tf_e
local function h1(p0)
end
local function h2(p0)
  if p0 ~= 1 then return p0 * 2 elseif p0 ~= 5 then return 4 else return p0 * 2 end
end
local function h3(p0)
  if p0 > 5 then return p0 - p0 elseif p0 <= p0 then return math.max(p0, 5) else return p0 end
end
local function f1(a, b)
    if h1(4) then
      print(b == 2)
    end
    for i20 = 1, 2 do
      local t21 = { i20, k = h2(math.max(b, 1)), h3(i20 % 3) <= h3(b - i20) }
    end
    for i32 = 1, 2 do
      if h2(b) <= h2(i32) then continue end
    end
end
print(f1(6, 9))
--@ tf_f
local function h1(p0)
end
local function h2(p0)
  if p0 ~= 1 then return p0 * 2 elseif p0 ~= 5 then return 4 else return p0 * 2 end
end
local function h3(p0)
  if p0 > 5 then return p0 - p0 elseif p0 <= p0 then return math.max(p0, 5) else return p0 end
end
local function f1(a, b)
    if h1(4) then
      print(b == 2)
    end
    for i20 = 1, 2 do
      local t21 = { h2(i20 % 2), k = b, h3(i20 % 3) <= h3(b - i20) }
    end
    for i32 = 1, 2 do
      if h2(b) <= h2(i32) then continue end
    end
end
print(f1(6, 9))
--@ w_b3
local function upd(t, k, v) t[k] = v print("set", k, v) end
local function p(v) print("eval", v) return v end
local t = {}
upd(t, p("k"), p("v"))
local k2, v2 = p("k2"), p("v2")
t[k2] = v2
print("set", k2, v2)
t[p("k3")] = p("v3")
print("set", "k3", "v3")
local function add(a, b) local s = a + b print("sum", s) return s end
local i = tonumber("5")
local s1 = i + i
print("sum", s1)
local s2 = 2 + i
print("sum", s2)
add(i, 1)
add(1, i)
local function q(a) local b = a * 2 local c = a + b print(b, c) return c end
q(i) q(3)
local z = i * 2
local zz = i + z
print(z, zz)
print(zz)
--@ w_c1
local function add(a, b) local s = a + b print("sum", s) return s end
local i = tonumber("5")
add(i, 1)
add(1, i)
--@ w_c2
local function add(a, b) local s = a * b print("mul", s) return s end
local i = tonumber("5")
add(i, i)
add(7, i)
--@ w_h5
local function f(a) local t = 0 for i = 1, a do t += i end print("t", t) return t end
local i = tonumber("3")
f(i) f(3) f(2)
print(f(4))
--@ w_k2
local state = 1
local function step() state = state + 1 return true end
while state < 5 do
  if state == 1 then step() end
  if state == 2 then step() end
  if state == 1 then print("no") elseif state == 3 then step() end
  print(state)
  state += 1
end
local a, b = 1, nil
local function set() b = 2 end
if a and not b then set() end
if a and not b then print("no") else print("yes") end
local flag = false
for i = 1, 3 do
  if not flag then flag = i == 2 print("f", i) end
  if not flag then print("g", i) end
end
--@ w_r1
local state = 1
local function step() state = state + 1 end
while state < 5 do
  if state == 1 then step() end
  if state == 2 then step() end
  if state == 1 then print("no") elseif state == 3 then step() end
  print(state)
  state += 1
end
--@ x1
local function find(rows, want)
    for r = 1, #rows do
        for c = 1, #rows[r] do
            if rows[r][c] == want then
                return r * 10 + c
            end
        end
        print("row", r)
    end
    return -1
end
local grid = { { 1, 2 }, { 3, 4 }, { 5 } }
local a = find(grid, 4)
for i, v in ipairs({ a, 1 }) do
    if v > 1 then print("big", i, v) else print("small", i, -v) end
end
local b = find(grid, 9)
print(b)
--@ x2
local function find(rows, want)
    local r = 1
    while r <= #rows do
        local c = 1
        while true do
            if rows[r][c] == nil then break end
            if rows[r][c] == want then
                print("hit", r, c)
                return r * 10 + c
            end
            c += 1
        end
        print("row", r)
        r += 1
    end
    print("none")
    return -1
end
local function use(grid, want)
    local a = find(grid, want)
    for i, v in ipairs({ a, 1 }) do
        if v > 1 then print("big", i, v) else print("small", i, -v) end
    end
    return a
end
local grid = { { 1, 2 }, { 3, 4 }, { 5 } }
print(use(grid, 4), use(grid, 9))
--@ x3
local function scan(rows, want)
    for r, row in rows do
        repeat
            local v = table.remove(row)
            if v == want then
                return r, "found"
            end
            if v == nil then break end
            print("seen", v)
        until v > 4
        if #row == 1 then
            return r, "one"
        end
    end
    return 0, "end"
end
local function use(want)
    local where, how = scan({ { 1, 2 }, { 3, 6, 4 }, { 5 } }, want)
    if where > 0 then
        for i = 1, where do
            if i % 2 == 0 then print(how, i) else print("odd", i) end
        end
    else
        print("nothing", how)
    end
    return where
end
print(use(3)) print(use(6)) print(use(99)) print(use(2))
--@ y1
local function f(a, b)
  local flag = a > 2
    local c2 = 0
    while c2 < 2 do
      c2 += 1
      flag = a % 2 == 1
    end
  local c11 = 0
  repeat
    flag = t ~= 4
  until c11 >= 1 or b % 3 == 1
  return t, flag
end
print(f(0, 7))
--@ y2
local function f(a, b)
    local flag = a > 2
    print(flag)
    repeat
        flag = b ~= 4
        b += 1
    until b % 3 == 1
    return b, flag
end
print(f(0, 7))
print(f(3, 3))
local function g(a, b)
    local n = a + 2
    print(n)
    repeat
        n = b * 2
        b += 1
    until b % 3 == 1
    return b, n
end
print(g(0, 7))
local function h(a, b)
    local n = a + 2
    while true do
        n = b * 2
        b += 1
        if b % 3 == 1 then break end
    end
    return b, n
end
print(h(0, 7))
--@ y3
local function f(b)
    local flag = b > 2
    local c = 0
    while c < 2 do
        c += 1
        flag = b % 2 == 1
    end
    repeat
        flag = c ~= 4
        c += 1
    until c > 4
    return b, flag
end
print(f(7))
--@ y4
local function f(b)
    local flag = b + 2
    local c = 0
    while c < 2 do
        c += 1
        flag = b * 2
    end
    repeat
        flag = c * 4
        c += 1
    until c > 4
    return b, flag
end
print(f(7))
--@ y5
local function f(b)
    local flag = b > 2
    local c = 0 print(flag)
    while c < 2 do
        c += 1
        flag = b % 2 == 1
    end
    repeat
        flag = c ~= 4
        c += 1
    until c > 4
    return b, flag
end
print(f(7))
--@ y6
local function f(b)
    local flag = b > 2
    local c = 0
    while c < 2 do
        c += 1
        flag = b % 2 == 1
    end
    repeat
        flag = not c
        c += 1
    until c > 4
    return b, flag
end
print(f(7))
--@ y7
local function f(b)
    local flag = b > 2
    local c = 0
    while c < 2 do
        c += 1
        flag = not b
    end
    repeat
        flag = c ~= 4
        c += 1
    until c > 4
    return b, flag
end
print(f(7))
--@ y8
local function f(b)
    local flag = b > 2
    local c = 0
    while c < 2 do
        c += 1
        flag = b % 2 == 1
    end
    repeat
        flag = c ~= 4
        c += 1
    until c > 4
    return flag, b
end
print(f(7))
--@ y9
local total = 0
local function h2(p2)
  if p2 % 4 == 0 then return end
  total += #tostring(p2)
end
local function f0(a, b)
  local c6 = 0
  repeat
    c6 += 1
    h2(math.max(b, 1))
    h2(c6 + 4)
  until c6 > 2
end
print(f0(0, 7))
print(total)
--@ z_20515
local function f(a, b)
  local t = 0
  if b < 6 then
    local l1 = t + 1
    print(l1)
  end
  local c10 = 0
    c10 += 1
    for k13, v14 in ipairs({2, 2, 5}) do
      for k15, v16 in ipairs({3, 4, 3}) do
        if c10 ~= 4 then t += 2 else t -= 1 end
      end
    end
  return t, flag
end
print(f(0, 7))
--@ z_20528
  local w4 = 0
  while true do
    w4 += 1
    if w4 > 1 then break end
    if true then
      print("j5") break
    end
    if a < 5 then t += 2 else t -= 1 end
  end
--@ z_20664
local function f(a, b)
  if b > 0 then
    local w6 = 0
    while true do
      w6 += 1
      if w6 > 3 then break end
      if false then
        return t, "r7"
      end
    end
  end
  local c14 = 0
end
print(f(0, 7))
--@ z_21038
local function f(a, b)
  if true then
    if flag then
      while true do
      end
    end
  elseif t % 3 == 1 then
  end
  local w8 = 0
  while true do
    w8 += 1
    if w8 > 1 then break end
      print(l10)
  end
end
print(f(0, 7))
--@ z_21407
local function f(a, b)
  local t = 0
  local c2 = 0
  while c2 < 4 do
    c2 += 1
    local c3 = 0
  end
  local w9 = 0
  while true do
    w9 += 1
    if w9 > 1 then break end
    for k11, v12 in ipairs({4, 3, 4}) do
      for k14, v15 in pairs({1, 2, 3}) do
        t += w9
      end
    end
  end
  return t, flag
end
print(f(0, 7))
--@ z_21654
local function f(a, b)
  local t = 0
  local c2 = 0
  while c2 < 3 do
    c2 += 1
    local c8 = 0
  end
  local c10 = 0
    c10 += 1
    for k11, v12 in pairs({5, 1, 1}) do
      for k13, v14 in ipairs({2, 4, 3}) do
        t += c10
      end
    end
  return t, flag
end
print(f(0, 7))
--@ z_21891
local function f(a, b)
  local c3 = 0
  repeat
    c3 += 1
    if b > 5 then
      if b > 1 then
        break
      end
    elseif t ~= 3 then
      if flag then
        return t, "r8"
      end
    end
  until c3 >= 1 or true
  return t, flag
end
print(f(4, 5))
--@ z_22033
local function f(a, b)
  local t = 0
  if t < 2 then
    local c6 = 0
    while c6 < 4 do
      c6 += 1
      for k8, v9 in ipairs({4, 4, 5}) do
      end
      if false then
        return t, "r10"
      end
    end
  end
    if t % 3 == 0 then t += 3 else t -= 1 end
  local l18 = b + 2
  print(l18)
end
print(f(0, 7))
--@ z_22413
local function f(a, b)
  if not flag then
    if a > 2 then
      repeat
      until c20 >= 3
    end
  else
    local w21 = 0
  end
  for i24 = 3, 1, -1 do
    print(l25)
  end
end
print(f(0, 7))
--@ z_22470
local function f(a, b)
  local t = 0
  if a < 3 then
    local l2 = b + 1
    print(l2)
  end
  local c13 = 0
    c13 += 1
  for k22, v23 in ipairs({3, 4, 1}) do
    for k24, v25 in ipairs({1, 2, 5}) do
      local w26 = 0
        w26 += 1
        t += v25
    end
  end
  return t, flag
end
print(f(0, 7))
--@ z_25055
  local w10 = 0
  while true do
    w10 += 1
    if w10 > 1 then break end
    if true then
      print("j11") break
    end
    local c13 = 0
  end
--@ z_25247
local function f(a, b)
  local flag = a > 2
  for i1 = 1, 3 do
      flag = b == 0
  end
  local c4 = 0
  repeat
    c4 += 1
    flag = c4 < 5
    flag = false
  until c4 >= 4
  return t, flag
end
print(f(3, 0))
--@ z_25279
local function f(a, b)
  local t = 0
  local w1 = 0
  while true do
    w1 += 1
    if w1 > 2 then break end
    if true then
      print("j2") break
    end
    local c3 = 0
  end
  flag = not flag
  print("p14", b, t)
  if b > 0 and t % 2 == 0 then t += 2 else t -= 1 end
  return t, flag
end
print(f(1, 2))
print(f(3, 0))
print(f(4, 5))
print(f(0, 7))
--@ z_31894
local function f(a, b)
  local t = 0
  local c1 = 0
  while c1 < 3 do
    c1 += 1
    local l2 = c1 + 1
  end
  local w23 = 0
  while true do
    w23 += 1
    if w23 > 3 then break end
    for k24, v25 in ipairs({3, 3, 1}) do
        if w23 > 2 then t += 1 else t -= 1 end
      for k29, v30 in ipairs({5, 3, 2}) do
      end
    end
  end
  return t, flag
end
print(f(0, 7))
--@ z_b1
local function f(a, b)
  if a <= 9 then
    if a > 2 then
      repeat
      until c20 ~= 3
    end
  else
    print("x")
  end
  print("after")
end
f(0) f(3) f(10)
--@ board
local function collect(rows)
    local picked = {}
    local found = nil
    for r = 1, #rows do
        local row = rows[r]
        local stopped = false
        for c = 1, #row do
            local what
            if row[c] == "-" then
                what = "gap"
            elseif row[c] == "!" then
                what = "stop"
            else
                what = "mark"
            end
            if what == "gap" then
                break
            elseif what == "stop" then
                found = r .. ":" .. c
                stopped = true
                break
            end
            picked[#picked + 1] = row[c]
        end
        if stopped then
            break
        end
    end
    return table.concat(picked, " "), found
end
print(collect({ { "a", "b" }, { "-", "c", "d" }, { "e", "!", "f" }, { "g" } }))
print(collect({ { "x" }, { "y", "z" } }))
--@ board2
local function f(rows)
    local out = {}
    for r = 1, #rows do
        local row = rows[r]
        local stopped = false
        for c = 1, #row do
            local v = row[c]
            if v == 1 then
                break
            elseif v == 2 then
                stopped = true
                break
            end
            out[#out + 1] = v
        end
        if stopped then
            break
        end
    end
    return table.concat(out, " ")
end
print(f({ { 5, 1, 6 }, { 7, 2, 8 }, { 9 } }))
--@ board3
local function f(rows)
    local out = {}
    for r, row in rows do
        local stopped = false
        for c, v in row do
            if v == 1 then
                break
            elseif v == 2 then
                stopped = true
                break
            end
            out[#out + 1] = v
        end
        if stopped then
            break
        end
    end
    return table.concat(out, " ")
end
print(f({ { 5, 1, 6 }, { 7, 2, 8 }, { 9 } }))
--@ board4
local function f(rows)
    local out = {}
    local r = 1
    while r <= #rows do
        local row = rows[r]
        local stopped = false
        local c = 1
        while c <= #row do
            local v = row[c]
            if v == 1 then
                break
            elseif v == 2 then
                stopped = true
                break
            end
            out[#out + 1] = v
            c += 1
        end
        if stopped then
            break
        end
        r += 1
    end
    return table.concat(out, " ")
end
print(f({ { 5, 1, 6 }, { 7, 2, 8 }, { 9 } }))
--@ cell
local function ready(count, need)
    return count >= need
end
local function pull(limit, need)
    local out, count = {}, 0
    repeat
        local changed = false
        local function mark()
            changed = true
        end
        if not ready(count, need) then
            mark()
            count += 1
        else
            table.insert(out, "p" .. count)
        end
    until not changed or count >= limit
    return #out, count
end
print(pull(5, 2), pull(1, 3), pull(5, 9))
local function outer(items, visit)
    local seen = 0
    for i = 1, 3 do
        local stop = false
        for _, item in ipairs(items) do
            visit(item, function() stop = true end)
            seen += item
            if stop then
                break
            end
        end
        if stop then
            break
        end
    end
    return seen
end
print(outer({ 1, 2, 3 }, function(item, halt) if item == 2 then halt() end end))
print(outer({ 1, 2, 3 }, function() end))
--@ imports
local function start(body)
    return coroutine.create(body)
end
local function run(body)
    local worker = start(body)
    local ok, value = coroutine.resume(worker)
    return ok, value, coroutine.status(worker)
end
print(run(function() return 5 end))
print(run(function() coroutine.yield(6) end))
--@ inline1
local function blend(give, take)
    return (give + take) * 2
end
local function cost(from, to)
    return from * to + from
end
local function span(low, high)
    local mid = low + high
    return mid * mid - low
end
local module = {}
function module.both(a, b)
    return blend(a, b) + blend(b, a)
end
function module.twice(a, b)
    return cost(a, b) * 2
end
function module.sum(a, b)
    return span(a, b) + span(b, a)
end
print(module.both(3, 4), module.twice(3, 4), module.sum(3, 4))
print(module.both(1, 9), module.twice(5, 2), module.sum(6, 2))
--@ inline2
local function advance(count, tag)
    count = count + 1
    return count, tag
end
local function swapIn(first, second, third)
    return third, first * 2, second
end
local module = {}
function module.next(count, tag)
    local n, t = advance(count, tag)
    return n * 10 + t
end
function module.back(count, tag)
    local n, t = advance(tag, count)
    return n - t
end
function module.turn(a, b, c)
    local x, y, z = swapIn(a, b, c)
    return x * 100 + y * 10 + z
end
print(module.next(1, 2), module.back(1, 2), module.turn(1, 2, 3))
--@ scan
local function scan(lines, limit)
    local widths = {}
    for number, line in lines do
        local at, width = 1, 0
        while at <= #line do
            local ch = string.sub(line, at, at)
            if ch == "-" then
                width += 2
                if width > limit then
                    return widths, number
                end
            else
                width += 1
            end
            at += 1
        end
        widths[number] = width
    end
    return widths, 0
end
for limit = 2, 7 do
    local widths, stopped = scan({ "ab-", "", "--c-", "abc" }, limit)
    print(limit, stopped, table.concat(widths, ","))
end
--@ scan2
local function scan(lines, limit)
    local widths = {}
    for number, line in ipairs(lines) do
        local at, width = 1, 0
        widths[number] = 0
        while at <= #line do
            local ch = string.sub(line, at, at)
            if ch == "-" then
                width += 2
                if width > limit then
                    return widths, number
                end
                widths[number] = width
            else
                widths[number] += 1
            end
            at += 1
        end
    end
    return widths, 0
end
for limit = 2, 7 do
    local widths, stopped = scan({ "ab-", "", "--c-", "abc" }, limit)
    print(limit, stopped, table.concat(widths, ","))
end
--@ stuck
local function turnsUntil(limit)
    local state, turns = 1, 0
    while state ~= 0 do
        if state == 1 then
            state = 2
        elseif state == 2 then
            state = 3
        elseif state == 3 then
            turns += 1
            if turns > limit then
                return turns
            end
            state = 2
        end
    end
    return -1
end
local function nested(limit)
    local state, seen = 1, {}
    while state ~= 0 do
        if state == 1 then
            local inner = 5
            while inner ~= 0 do
                if inner == 5 then
                    seen[#seen + 1] = #seen
                    inner = 6
                elseif inner == 6 then
                    if #seen > limit then
                        return table.concat(seen, " ")
                    end
                    inner = 5
                elseif inner == 7 then
                    inner = 0
                end
            end
            state = 2
        elseif state == 2 then
            state = 1
        elseif state == 3 then
            state = 0
        end
    end
    return "done"
end
print(turnsUntil(0), turnsUntil(3), nested(1), nested(4))
--@ varargs
local function collect(limit, ...)
    local state, at, found, count = 7, 1, {}, 0
    while state ~= 0 do
        if state == 7 then
            count = #{ ... }
            state = 9
        elseif state == 9 then
            if at > limit then
                state = 4
            else
                found[#found + 1] = (select(at, ...)) or "none"
                at += 1
            end
        elseif state == 4 then
            state = 0
        end
    end
    return table.concat(found, " "), count
end
print(collect(2, "a", "b", "c"))
print(collect(4, "a", "b"))
print(collect(0))
