--@ closures-identity
local top = 5
local function f(n)
	local a, b, c, d = {}, {}, {}, {}
	for i = 1, n do
		a[i] = function() return top end
		b[i] = function() return i end
		c[i] = function() return n end
		d[i] = function() return 1 end
	end
	print(a[1] == a[2], b[1] == b[2], c[1] == c[2], d[1] == d[2])
	return a[1], c[1], d[1]
end
local x1, y1, z1 = f(3)
local x2, y2, z2 = f(3)
print(x1 == x2, y1 == y2, z1 == z2)
--@ closures-repeat_break
local function f(n, m)
	local fns = {}
	local i = 0
	repeat
		i += 1
		local x = i
		fns[i] = function() return x end
		local function set(v) x = v end
		if i == m then set(100) break end
		set(x * 2)
	until x >= n
	for k, g in fns do print(k, g()) end
	print(i)
end
f(8, 99) f(8, 2) f(1, 1)
--@ closures-repeat_close
local function f(n, m)
	local fns = {}
	local i = 0
	repeat
		i += 1
		local x = i * 10
		local y = 0
		fns[#fns+1] = function() y += 1; return x + y end
		if i == m then continue end
		x += 1
	until (function() return x end)() > n * 10 or i > 5
	for k, g in fns do print(k, g(), g()) end
end
f(3, 2) f(2, 9)
--@ closures2-inl_closure
local function mk(a, b)
	return function() a += 1 return a, b end
end
local function mkc(v) return function() return v end end
local function f(n)
	local fs = {}
	for i = 1, n do
		fs[#fs+1] = mk(i, 7)
		fs[#fs+1] = mk(5, i)
		fs[#fs+1] = mkc(3)
		fs[#fs+1] = mkc("s")
		fs[#fs+1] = mkc(nil)
	end
	for _, g in fs do print(g()) print(g()) end
	print(fs[3] == fs[8], fs[4] == fs[9])
end
f(2)
local c = mkc(1); local d = mkc(1)
print(c == d, c(), d())
--@ closures2-many_locals199
local function f(p)
local v1 = p + 1
local v2 = p + 2
local v3 = p + 3
local v4 = p + 4
local v5 = p + 5
local v6 = p + 6
local v7 = p + 7
local v8 = p + 8
local v9 = p + 9
local v10 = p + 10
local v11 = p + 11
local v12 = p + 12
local v13 = p + 13
local v14 = p + 14
local v15 = p + 15
local v16 = p + 16
local v17 = p + 17
local v18 = p + 18
local v19 = p + 19
local v20 = p + 20
local v21 = p + 21
local v22 = p + 22
local v23 = p + 23
local v24 = p + 24
local v25 = p + 25
local v26 = p + 26
local v27 = p + 27
local v28 = p + 28
local v29 = p + 29
local v30 = p + 30
local v31 = p + 31
local v32 = p + 32
local v33 = p + 33
local v34 = p + 34
local v35 = p + 35
local v36 = p + 36
local v37 = p + 37
local v38 = p + 38
local v39 = p + 39
local v40 = p + 40
local v41 = p + 41
local v42 = p + 42
local v43 = p + 43
local v44 = p + 44
local v45 = p + 45
local v46 = p + 46
local v47 = p + 47
local v48 = p + 48
local v49 = p + 49
local v50 = p + 50
local v51 = p + 51
local v52 = p + 52
local v53 = p + 53
local v54 = p + 54
local v55 = p + 55
local v56 = p + 56
local v57 = p + 57
local v58 = p + 58
local v59 = p + 59
local v60 = p + 60
local v61 = p + 61
local v62 = p + 62
local v63 = p + 63
local v64 = p + 64
local v65 = p + 65
local v66 = p + 66
local v67 = p + 67
local v68 = p + 68
local v69 = p + 69
local v70 = p + 70
local v71 = p + 71
local v72 = p + 72
local v73 = p + 73
local v74 = p + 74
local v75 = p + 75
local v76 = p + 76
local v77 = p + 77
local v78 = p + 78
local v79 = p + 79
local v80 = p + 80
local v81 = p + 81
local v82 = p + 82
local v83 = p + 83
local v84 = p + 84
local v85 = p + 85
local v86 = p + 86
local v87 = p + 87
local v88 = p + 88
local v89 = p + 89
local v90 = p + 90
local v91 = p + 91
local v92 = p + 92
local v93 = p + 93
local v94 = p + 94
local v95 = p + 95
local v96 = p + 96
local v97 = p + 97
local v98 = p + 98
local v99 = p + 99
local v100 = p + 100
local v101 = p + 101
local v102 = p + 102
local v103 = p + 103
local v104 = p + 104
local v105 = p + 105
local v106 = p + 106
local v107 = p + 107
local v108 = p + 108
local v109 = p + 109
local v110 = p + 110
local v111 = p + 111
local v112 = p + 112
local v113 = p + 113
local v114 = p + 114
local v115 = p + 115
local v116 = p + 116
local v117 = p + 117
local v118 = p + 118
local v119 = p + 119
local v120 = p + 120
local v121 = p + 121
local v122 = p + 122
local v123 = p + 123
local v124 = p + 124
local v125 = p + 125
local v126 = p + 126
local v127 = p + 127
local v128 = p + 128
local v129 = p + 129
local v130 = p + 130
local v131 = p + 131
local v132 = p + 132
local v133 = p + 133
local v134 = p + 134
local v135 = p + 135
local v136 = p + 136
local v137 = p + 137
local v138 = p + 138
local v139 = p + 139
local v140 = p + 140
local v141 = p + 141
local v142 = p + 142
local v143 = p + 143
local v144 = p + 144
local v145 = p + 145
local v146 = p + 146
local v147 = p + 147
local v148 = p + 148
local v149 = p + 149
local v150 = p + 150
local v151 = p + 151
local v152 = p + 152
local v153 = p + 153
local v154 = p + 154
local v155 = p + 155
local v156 = p + 156
local v157 = p + 157
local v158 = p + 158
local v159 = p + 159
local v160 = p + 160
local v161 = p + 161
local v162 = p + 162
local v163 = p + 163
local v164 = p + 164
local v165 = p + 165
local v166 = p + 166
local v167 = p + 167
local v168 = p + 168
local v169 = p + 169
local v170 = p + 170
local v171 = p + 171
local v172 = p + 172
local v173 = p + 173
local v174 = p + 174
local v175 = p + 175
local v176 = p + 176
local v177 = p + 177
local v178 = p + 178
local v179 = p + 179
local v180 = p + 180
local v181 = p + 181
local v182 = p + 182
local v183 = p + 183
local v184 = p + 184
local v185 = p + 185
local v186 = p + 186
local v187 = p + 187
local v188 = p + 188
local v189 = p + 189
local v190 = p + 190
local v191 = p + 191
local v192 = p + 192
local v193 = p + 193
local v194 = p + 194
local v195 = p + 195
local v196 = p + 196
local v197 = p + 197
local v198 = p + 198
local g = function() v1 += 1; v100 += 2; v198 += 3; return v1 + v100 + v198 end
print(g(), v1, v100, v198)
print(v1, v5, v9, v13, v17, v21, v25, v29, v33, v37)
print(v41, v45, v49, v53, v57, v61, v65, v69, v73, v77)
print(v81, v85, v89, v93, v97, v101, v105, v109, v113, v117)
print(v121, v125, v129, v133, v137, v141, v145, v149, v153, v157)
print(v161, v165, v169, v173, v177, v181, v185, v189, v193, v197)
end
f(1) f(50)
--@ closures3-nest_loop_cap
local function f(n)
	local fs = {}
	for i = 1, n do
		local acc = 0
		local j = 0
		while j < i do
			j += 1
			local k = j
			if k == 2 then
				fs[#fs+1] = function() acc += k return acc end
				continue
			elseif k == 3 then
				k += 10
				fs[#fs+1] = function() return k, acc end
				break
			end
			acc += 100
			fs[#fs+1] = function() return acc, k end
		end
		fs[#fs+1] = function() acc += 1 return acc, j end
	end
	for x, g in fs do print(x, g()) end
end
f(1) f(4)
--@ closures3-rep_cont_until_clos
local function f(n)
	local fs = {}
	local i = 0
	repeat
		i += 1
		local a = i
		fs[#fs+1] = function() a += 1 return a end
		if i % 2 == 0 then continue end
		local b = a * 10
		fs[#fs+1] = function() b += 1 return b end
		do local c = b; fs[#fs+1] = function() c += a return c end end
		a += 100
	until a > n or (function() a += 1000 return i >= 6 end)()
	for _, g in fs do print(g()) print(g()) end
end
f(4) f(200)
--@ closures4-pcall_nest
local function f(n)
	local total = 0
	local trail = {}
	for i = 1, n do
		local ok, err = pcall(function()
			for j = 1, i do
				local c = j
				local cl = function() c += 1 total += c return c end
				local ok2 = pcall(function()
					cl()
					if c % 2 == 0 then error({c}) end
				end)
				if not ok2 then trail[#trail+1] = "e" .. c; continue end
				if j > 2 then return "ret" end
				trail[#trail+1] = cl
			end
			if i % 3 == 0 then error("big", 0) end
			return "end"
		end)
		trail[#trail+1] = tostring(ok) .. tostring(err)
		if not ok then break end
	end
	for _, v in trail do print(type(v) == "function" and v() or v) end
	print(total)
end
f(5)
--@ export-e2
export local a, b = 1, 2
export local c
local function swap() a, b = b, a c = a + b end
swap()
print(a, b, c)
for i = 1, 3 do a += i; swap() end
print(a, b, c)
export function mk() return function() a += 1 return a end end
local g = mk()
print(g(), a, g(), a)
--@ inline-cap_multi
local function two(v) if v > 1 then return v, v + 1 end return 0, v end
local function run(t) local a, b = 1, 2 local function p() return a, b end for _, v in t do a, b = two(v) print(a, b, p()) a, b = two(a + b) print(p()) end end
run({0, 2, 4})
--@ inline-captured_target
local function f(x) if x > 2 then return x end local y = x + 1 return y * 10 end
local function run(t) local r = 0 local function peek() return r end for i = 1, #t do r = f(t[i]) print(r, peek()) r = f(peek()) print(r) end local a, b = 1, 2 local function p2() return a, b end local function two(v) a = v + a return a, b + v end a, b = two(t[1]) print(a, b, p2()) end
run({1,2,3})
--@ inline-closure_while_inlined
local function build(n, out) local i = 0 while i < n do i += 1 local x = i if x % 2 == 0 then continue end out[#out+1] = function() x += i return x end if x > 3 then break end end repeat local y = i i -= 1 out[#out+1] = function() return y, i end until y < 3 return #out end
local function run(n) local out = {} local r = build(n, out) print(r) for _, f in ipairs(out) do print(f()) print(f()) end end
run(6) run(2)
--@ inline-fastcall3
local function run(t, a, b, c) print(math.clamp(a, b, c), math.clamp(t.x, b, 10), math.max(a, b, c), bit32.replace(a, b, c), rawset(t, a, b) == t, vector.create(a, b, c), math.clamp(t.x, t.y, t.z), string.sub("abcdef", a, c), math.lerp(a, b, c)) print(pcall(math.clamp, a, c, b)) print(math.map(a,b,c,a,b)) end
run({x=5,y=1,z=3}, 2, 3, 4)
--@ inline-fastcall_multret
local function two() return 3, 4 end
local function none() return end
local function run(t) print(math.max(two())) print(math.max(1, two())) print(math.abs((two()))) print(pcall(math.abs, none())) print(select("#", math.floor(t.v, two()))) print(math.min(t.v, two())) local a = math.floor(t.v + 0.5) local b = math.ceil(t.v / 3) print(a, b) print(rawget(t, "v"), rawequal(t, t), rawset(t, "w", two()) == t, t.w) print(string.char(t.v, two()), bit32.band(two())) print(table.unpack({two()})) print(table.insert(t, (two())), #t, t[1]) table.insert(t, 1, two and 9) print(t[1], t[2]) print(pcall(table.insert, t, two())) end
run({v=65})
--@ inline-fold_bit32
local function run(t) local x = t.x print(bit32.arshift(-8, 1), bit32.arshift(8, -2), bit32.band(0xff, 0x0f), bit32.band(), bit32.bor(), bit32.bxor(1,2,4), bit32.bnot(0), bit32.btest(5, 2), bit32.btest(5,4), bit32.countlz(0), bit32.countrz(0), bit32.extract(0xabcd, 4, 4), bit32.extract(x, 4, 8), bit32.extract(x, 0), bit32.extract(x, 31), bit32.lrotate(1, -1), bit32.rrotate(1, 1), bit32.lshift(1, 40), bit32.rshift(-1, 28), bit32.replace(0, 5, 2, 3), bit32.replace(x, 1, 3), bit32.byteswap(x), bit32.band(-1.5, 3), bit32.bor(2^32+1, 0)) print(bit32.extract(x, 8, 16), bit32.band(x, 15), bit32.band(x, 15, 7)) end
run({x=0xdeadbeef})
--@ inline-fold_vec_special
local function run(t) local a = vector.create(0/0, 1/0, -0) local b = vector.create(-0, 0, 0) local c = vector.create(0, 0, 0) print(a, 1/a.z, 1/b.x, 1/c.x, 1/b.y, b == c, a == a) print(1/(-c).x, 1/(c * -1).y, 1/(b + c).x, 1/(b - c).x) local d = {b, c} print(1/d[1].x, 1/d[2].x) print(vector.create(1,2), vector.create(1e40, 0.1, -1e-46)) end
run(1)
--@ inline-unroll_negzero
local function run(t) for i = -0, 2 do print(i, 1/i, i == 0) end for i = 0, -2, -1 do print(1/i) end for i = -0, -0 do print(1/i, t) end for i = 1, 2, 0.5 do print(i) end for i = 3, 1 do print("never") end for i = 0.1, 0.35, 0.1 do print(i) end end
run(1)
--@ jumps-capture_brk
local function f(n)
  local fs = {}
  for i=1,n do
    local x = i*10
    local function get() return x end
    fs[#fs+1] = get
    if i == 4 then break end
    x += 1
    if i % 2 == 0 then continue end
    x += 100
  end
  local k = 0
  while k < n do
    k += 1
    local y = k
    fs[#fs+1] = function() y += 1 return y end
    if k > 2 then break end
  end
  local j = 0
  repeat
    j += 1
    local z = j
    fs[#fs+1] = function() return z end
    if j == 2 then continue end
    z *= 3
  until z > 6 or j > 5
  local out = {}
  for _,g in fs do out[#out+1] = g() end
  return table.concat(out,",")
end
print(f(2)); print(f(7))
--@ jumps-cmp_nan
local function f(a,b)
  local r = {}
  if a < b then table.insert(r,"lt") else table.insert(r,"nlt") end
  if a > b then table.insert(r,"gt") end
  if a >= b then table.insert(r,"ge") else table.insert(r,"nge") end
  if not (a <= b) then table.insert(r,"nle") end
  if not (a > b) then table.insert(r,"ngt") else table.insert(r,"Gt") end
  local v1, v2, v3, v4 = a<b, a>b, not(a>=b), not (not (a <= b))
  table.insert(r, tostring(v1)..tostring(v2)..tostring(v3)..tostring(v4))
  return table.concat(r,",")
end
for _,p in {{1,2},{2,1},{1,1},{0/0,1},{1,0/0},{"a","b"}} do print(f(p[1],p[2])) end
print((pcall(f,1,"a")))
--@ jumps-cmp_order
local mt = {__lt=function(x,y) print("lt",x.n,y.n) return x.n<y.n end, __le=function(x,y) print("le",x.n,y.n) return x.n<=y.n end}
local function mk(n) return setmetatable({n=n},mt) end
local function g(n) print("g",n) return mk(n) end
local function f(a,b)
  if g(a) > g(b) then print("A") end
  if g(a) >= g(b) then print("B") else print("nB") end
  if not (g(b) > g(a)) then print("C") end
  local t = { g(a) >= g(b), g(b) < g(a) }
  print(t[1], t[2])
  local x = mk(a)
  if x > g(b) or g(a) > x then print("D") end
  while g(a) >= x and a < 3 do a += 1 end
  return a
end
print(f(1,2)); print(f(2,1))
--@ jumps-const_in_chain
local OFF, ON = false, true
local function s(x) print("s",x) return x end
local function f(a,b)
  if OFF or s(a) then print(1) else print(2) end
  if s(a) or OFF then print(3) else print(4) end
  if ON and s(a) then print(5) end
  if s(a) and ON then print(6) else print(7) end
  if s(a) or ON then print(8) else print(9) end
  if (s(a) or ON) and s(b) then print(10) else print(11) end
  if (s(a) and OFF) or s(b) then print(12) else print(13) end
  if s(a) or (s(b) and OFF) then print(14) else print(15) end
  if s(a) and (s(b) or ON) then print(16) else print(17) end
  if not (s(a) or OFF) then print(18) else print(19) end
  if (OFF and s(a)) or (ON or s(b)) then print(20) end
  local x = (s(a) and ON) or s(b)
  local y = (s(a) or OFF) and s(b)
  local z = s(a) and OFF or s(b)
  local w = s(a) or ON and s(b)
  print(x,y,z,w)
end
for _,a in {1,false} do for _,b in {2,false} do f(a,b) end end
--@ jumps-if_local
local function f(t)
  if local x = t.a then print("x", x) else print("nox") end
  local y = if local z = t.b then z + 1 else 0
  while local w = t.c do t.c = nil print(w) end
  return y
end
print(f({a=1,b=2,c=3})); print(f({}))
--@ jumps-vec_eq
local V = vector.create(1,2,3)
local function f(a)
  local r = a == V
  if a ~= V then print("ne") end
  if V == a then print("eq") end
  if a == vector.create(0,0,0) then print("zero") end
  local x = a == vector.create(1,2,3) or a
  return r, x
end
print(f(vector.create(1,2,3))); print(f(vector.create(0,0,0))); print(f(1))
--@ jumps-while_cond
local function f(t, lim)
  local i, n = 0, 0
  while (i < lim and t[i+1]) or (i < 2 and not t.stop) do i += 1; n += i end
  print(i,n)
  local j = 0
  while not (j >= lim or t[j+1] == nil) do j += 1 if j == 3 then continue end n -= 1 end
  print(j,n)
  local k = 0
  repeat k += 1 until k > lim or (not t[k]) and k ~= 1
  print(k)
  local m = 0
  repeat m += 1; local v = t[m] until not v or v == 3 or m >= lim
  print(m)
  local p = 0
  while true do
    p += 1
    if p > lim then break elseif t[p] == 2 then continue elseif not t[p] then break end
    n += t[p]
  end
  print(p,n)
  local q = 0
  while if q < 3 then t[q+1] else false do q += 1 end
  print(q)
  repeat q -= 1 until if t.stop then q < 0 else q < 1 or q == 2
  print(q)
end
f({1,2,3,4,5},4); f({1,2},10); f({},3); f({stop=true,1,2,3},3); f({3,3,3},0)
--@ loops-br1
local function f(n, m)
  local fs, log = {}, {}
  local a = 0
  while a < n do
    a += 1
    local x = a
    for b = 1, n do
      local y = x*10 + b
      for _, c in ipairs({1,2,3}) do
        local z = y*10 + c
        fs[#fs+1] = function() z += 1 return z end
        if c == m then break end
        if z % 7 == 0 then continue end
        if b == m and c == 2 then return fs, "r" end
        log[#log+1] = z
      end
      if b == a then fs[#fs+1] = function() return y end break end
      if y % 5 == 0 then continue end
      log[#log+1] = y
    end
    if x == m+1 then break end
  end
  return fs, table.concat(log, ",")
end
for _, a in {{3,2},{4,9},{5,1},{0,0}} do
  local fs, s = f(a[1], a[2])
  local o = {}
  for _, g in fs do o[#o+1] = g() end
  print(s, table.concat(o, " "))
end
--@ loops-const
local DEBUG = false
local ON = true
local function f(t, n)
  local c = 0
  while DEBUG do c += 100 end
  while ON do c += 1 if c > n then break end end
  repeat c += 1 until DEBUG or c > n+3
  repeat c += 1 if c < n+8 then continue end break until DEBUG
  repeat c += 1 until ON
  while 1 do c += 1 break end
  while "s" do if t[c] then return c, "t" end c += 1 if c > 30 then break end end
  while nil do c = 0 end
  repeat c -= 1 until nil or c < 25
  while t[1] and false do c = 0 end
  while t[1] or true do c += 1 if c > 40 then break end end
  repeat c += 1 until t[1] and false or c > 45
  repeat c += 1 until (t[1] or true) and c > 47
  for i = 1, 3 do if DEBUG then break end if ON then continue end c = 0 end
  for i = 1, n do if t[i] and false then break end if t[i] or true then c += 1 end end
  return c
end
print(f({}, 3)) print(f({true}, 5)) print(f({[31]=true}, 5))
--@ loops-fi2
local log = {}
local function iter(s, c)
  log[#log+1] = "it" .. tostring(c)
  c = (c or 0) + 1
  if c > s then return nil end
  return c, c*c, -c
end
local function mk(n) log[#log+1] = "mk" return iter, n, nil end
local function f(n)
  for a, b, c in mk(n) do log[#log+1] = a + b + c end
  for a in iter, n, 0 do log[#log+1] = a end
  local obj = setmetatable({}, {__iter = function() log[#log+1] = "iter" return iter, n end})
  for a, b in obj do log[#log+1] = a .. b end
  for a, b in coroutine.wrap(function() for i = 1, n do coroutine.yield(i, i+1) end end) do log[#log+1] = a*b end
  local ipairs = function(x) return iter, x end
  for a, b in ipairs(n) do log[#log+1] = b end
  for w in string.gmatch("ab cd", "%a+") do log[#log+1] = w end
end
f(3) print(table.concat(log, " "))
--@ loops-fl3
local function f(n)
  local fs = {}
  for i = 1, 3 do
    local x = i + n
    if i == 2 then
      fs[#fs+1] = function() x += 1 return x end
      continue
    end
    if x > 5 then
      fs[#fs+1] = function() return i, x end
      break
    end
    fs[#fs+1] = function() i += 1 return i end
  end
  for i = 1, 3 do
    i += n
    fs[#fs+1] = function() i += 1 return i end
  end
  local out = {}
  for _, g in ipairs(fs) do
    local a, b = g()
    out[#out+1] = tostring(a) .. ":" .. tostring(b)
    out[#out+1] = tostring((g()))
  end
  return table.concat(out, ",")
end
print(f(0)) print(f(4)) print(f(10))
--@ loops-nan
local function f(a, b)
  local c, o = 0, {}
  while a < b do c += 1 if c > 2 then break end end
  o[#o+1] = c; c = 0
  while not (a < b) do c += 1 if c > 2 then break end end
  o[#o+1] = c; c = 0
  while a >= b do c += 1 if c > 2 then break end end
  o[#o+1] = c; c = 0
  repeat c += 1 until a <= b or c > 3
  o[#o+1] = c; c = 0
  repeat c += 1 until not (a > b) or c > 3
  o[#o+1] = c; c = 0
  repeat c += 1 if c < 2 then continue end until not (a >= b and c < 4)
  o[#o+1] = c; c = 0
  for i = 1, 3 do if not (a < b) then continue end c += i end
  o[#o+1] = c; c = 0
  for i = 1, 3 do if a <= b then break end c += i end
  o[#o+1] = c; c = 0
  for i = a, b do c += 1 end
  o[#o+1] = c
  return table.concat(o, ",")
end
print(f(1,2)) print(f(2,1)) print(f(0/0, 1)) print(f(1, 0/0)) print(f(2,2))
--@ loops-ord
local log = {}
local function v(name, x) log[#log+1] = name return x end
local function f(x, n, t)
  local from = v("from", x)
  local to = v("to", n)
  local step = v("step", 1)
  for i = from, to, step do n -= 1 x += 10 to += 1 step += 1 end
  for i = v("a", 1), v("b", 2), v("c", 1) do end
  for i = 1, #t do if #t < 6 then table.insert(t, i) end end
  local lim = #t
  t[#t+1] = 0
  for i = lim, #t do log[#log+1] = i end
  for i = x, x + 2 do x += 10 log[#log+1] = i .. "/" .. x end
  local a, b = v("A", 1), v("B", 3)
  for i = b, a, -a do log[#log+1] = i end
  return n, x, to, step, #t
end
print(f(1, 3, {1,2,3})) print(table.concat(log, " "))
--@ loops-ru1
local function f(n)
  local fs = {}
  local i = 0
  repeat
    i += 1
    local v = i * 10
    local function g() v += 1 return v end
    fs[#fs+1] = g
    if i == 2 then continue end
    if i == 4 then break end
  until g() > n
  local o = {}
  for _, h in fs do o[#o+1] = h() end
  return table.concat(o, ","), i
end
print(f(0)) print(f(25)) print(f(100))
--@ loops-un1
local function f(n, t)
  local out = {}
  for i = 1, 3 do
    if i == n then continue end
    out[#out+1] = i
    if t[i] then break end
    out[#out+1] = -i
  end
  for i = 1, 3 do
    if t[i] then return "r" .. i, table.concat(out, ",") end
    out[#out+1] = i * 10
  end
  for i = 3, 1, -1 do
    for j = 1, 2 do
      if j == n then break end
      if i == n then continue end
      out[#out+1] = i*10+j
    end
  end
  for i = -1, 1, 0.5 do
    if i == 0 then out[#out+1] = "z" elseif i > 0 then out[#out+1] = i else continue end
  end
  return "e", table.concat(out, ",")
end
print(f(0, {})) print(f(2, {false,true})) print(f(3, {nil,nil,true})) print(f(1, {true}))
--@ loops-un6
local function h(x) print("h", x) return x end
local function f(t, n)
  local o = {}
  for i = 1, 3 do
    local v = h(i)
    if i == 1 then
      if t[v] then continue end
    elseif i == 2 then
      while n > 0 do
        n -= 1
        if n == 1 then break end
      end
      if t[v] then break end
    else
      for j = 1, i do
        o[#o+1] = function() return i, j, v end
      end
    end
    o[#o+1] = function() return v end
  end
  local r = {}
  for _, g in ipairs(o) do r[#r+1] = table.concat({g()}, ":") end
  return table.concat(r, " ")
end
print(f({}, 3)) print(f({true}, 0)) print(f({false,true}, 5))
--@ values-a7_duptable
local n = 0
local function s(x) n += 1; print("s", x, n); return x end
local function f(p)
  local a = {x=1, y="a", z=true, w=nil}
  local b = {x=p, y=2, x=3}
  local c = {x=s(1), y=s(2), x=s(3)}
  local d = {x=1, x=s(4)}
  local e = {x=s(5), x=1}
  local g = {x=1, x=2, y=p, y=4}
  local h = {a={b={c=p, d={p, p}}, e={}}, f={[p]=p}}
  local i = {x=nil, x=p}
  local j = {x=p, x=nil}
  local k = {x=5, y=6}; k.x = p; k.z = p
  local function show(t)
    local keys = {}
    for k, v in pairs(t) do keys[#keys+1] = k.."="..tostring(type(v)=="table" and "T" or v) end
    table.sort(keys)
    print(table.concat(keys, " "))
  end
  for _, t in ipairs{a,b,c,d,e,g,h,i,j,k} do show(t) end
  print(h.a.b.c, h.a.b.d[2], h.f[p], next(h.a.e))
end
f(5)
f("q")
--@ values-a9_interp
local function f(a, b, t)
  print(`x{a}y{b}z`)
  print(`{a}`, `{a}{b}`, ``, `plain`, `%`, `100% {a}%`, `{"lit"}-{a}-{"%s"}`, `{1}{true}{nil}`)
  print(`nested {`in {a} {b}`} end`)
  local s = `v={t.x + 1} {t.arr[1]} {t:m()} {select('#', t:m())}`
  print(s)
  print(`brace \{ \` \n {a}`)
  print(`{(t:two())}`, `{t:two()}`)
  local x = 0
  local function inc() x += 1; return x end
  print(`{inc()} {x} {inc()} {x}`)
  print(#`{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}{a}`)
  return `{a}` .. `-{b}` .. a
end
local t = {x=1, arr={2}, m=function(self) return self.x, 2 end, two=function() return "p", "q" end}
print(f(1, "%d", t))
print(f("%*", 2.5, t))
--@ values-h1_capture_order
local function f(t)
  local a, b, i = 1, 2, 1
  local function get() return a end
  local function bump() a = a + 10; i = i + 1; b = b + 100; return a end
  a, b = 7, get()
  print(a, b)
  b, a = get(), 3
  print(a, b)
  a, b = bump(), a
  print(a, b)
  b, a = a, bump()
  print(a, b)
  local r = a + bump(); print(r, a)
  r = bump() + a; print(r, a)
  r = a < bump(); print(r, a)
  r = a .. bump(); print(r, a)
  r = a and bump(); print(r, a)
  t[i] = bump(); print(i, t[i], t[i-1])
  t[a] = bump(); print(a, t[a], t[a-10])
  a += bump(); print(a)
  local k = i
  t[i], k = bump(), bump()
  print(t[i], t[i-1], t[i-2], k, i)
  local c, d = bump(), a
  print(c, d)
  local e, g = a, bump()
  print(e, g)
  r = {a, bump(), a, b}
  print(r[1], r[2], r[3], r[4])
  print(a, bump(), a, b)
  i = 1
  t[i] = {bump(), i}
  print(t[1] and t[1][1], t[i] and t[i][2], i)
end
f({})
--@ values-i1_manyk
local function f(x, y)
  local t = {}
  t[#t+1] = 0.5
  t[#t+1] = 1.5
  t[#t+1] = 2.5
  t[#t+1] = 3.5
  t[#t+1] = 4.5
  t[#t+1] = 5.5
  t[#t+1] = 6.5
  t[#t+1] = 7.5
  t[#t+1] = 8.5
  t[#t+1] = 9.5
  t[#t+1] = 10.5
  t[#t+1] = 11.5
  t[#t+1] = 12.5
  t[#t+1] = 13.5
  t[#t+1] = 14.5
  t[#t+1] = 15.5
  t[#t+1] = 16.5
  t[#t+1] = 17.5
  t[#t+1] = 18.5
  t[#t+1] = 19.5
  t[#t+1] = 20.5
  t[#t+1] = 21.5
  t[#t+1] = 22.5
  t[#t+1] = 23.5
  t[#t+1] = 24.5
  t[#t+1] = 25.5
  t[#t+1] = 26.5
  t[#t+1] = 27.5
  t[#t+1] = 28.5
  t[#t+1] = 29.5
  t[#t+1] = 30.5
  t[#t+1] = 31.5
  t[#t+1] = 32.5
  t[#t+1] = 33.5
  t[#t+1] = 34.5
  t[#t+1] = 35.5
  t[#t+1] = 36.5
  t[#t+1] = 37.5
  t[#t+1] = 38.5
  t[#t+1] = 39.5
  t[#t+1] = 40.5
  t[#t+1] = 41.5
  t[#t+1] = 42.5
  t[#t+1] = 43.5
  t[#t+1] = 44.5
  t[#t+1] = 45.5
  t[#t+1] = 46.5
  t[#t+1] = 47.5
  t[#t+1] = 48.5
  t[#t+1] = 49.5
  t[#t+1] = 50.5
  t[#t+1] = 51.5
  t[#t+1] = 52.5
  t[#t+1] = 53.5
  t[#t+1] = 54.5
  t[#t+1] = 55.5
  t[#t+1] = 56.5
  t[#t+1] = 57.5
  t[#t+1] = 58.5
  t[#t+1] = 59.5
  t[#t+1] = 60.5
  t[#t+1] = 61.5
  t[#t+1] = 62.5
  t[#t+1] = 63.5
  t[#t+1] = 64.5
  t[#t+1] = 65.5
  t[#t+1] = 66.5
  t[#t+1] = 67.5
  t[#t+1] = 68.5
  t[#t+1] = 69.5
  t[#t+1] = 70.5
  t[#t+1] = 71.5
  t[#t+1] = 72.5
  t[#t+1] = 73.5
  t[#t+1] = 74.5
  t[#t+1] = 75.5
  t[#t+1] = 76.5
  t[#t+1] = 77.5
  t[#t+1] = 78.5
  t[#t+1] = 79.5
  t[#t+1] = 80.5
  t[#t+1] = 81.5
  t[#t+1] = 82.5
  t[#t+1] = 83.5
  t[#t+1] = 84.5
  t[#t+1] = 85.5
  t[#t+1] = 86.5
  t[#t+1] = 87.5
  t[#t+1] = 88.5
  t[#t+1] = 89.5
  t[#t+1] = 90.5
  t[#t+1] = 91.5
  t[#t+1] = 92.5
  t[#t+1] = 93.5
  t[#t+1] = 94.5
  t[#t+1] = 95.5
  t[#t+1] = 96.5
  t[#t+1] = 97.5
  t[#t+1] = 98.5
  t[#t+1] = 99.5
  t[#t+1] = 100.5
  t[#t+1] = 101.5
  t[#t+1] = 102.5
  t[#t+1] = 103.5
  t[#t+1] = 104.5
  t[#t+1] = 105.5
  t[#t+1] = 106.5
  t[#t+1] = 107.5
  t[#t+1] = 108.5
  t[#t+1] = 109.5
  t[#t+1] = 110.5
  t[#t+1] = 111.5
  t[#t+1] = 112.5
  t[#t+1] = 113.5
  t[#t+1] = 114.5
  t[#t+1] = 115.5
  t[#t+1] = 116.5
  t[#t+1] = 117.5
  t[#t+1] = 118.5
  t[#t+1] = 119.5
  t[#t+1] = 120.5
  t[#t+1] = 121.5
  t[#t+1] = 122.5
  t[#t+1] = 123.5
  t[#t+1] = 124.5
  t[#t+1] = 125.5
  t[#t+1] = 126.5
  t[#t+1] = 127.5
  t[#t+1] = 128.5
  t[#t+1] = 129.5
  t[#t+1] = 130.5
  t[#t+1] = 131.5
  t[#t+1] = 132.5
  t[#t+1] = 133.5
  t[#t+1] = 134.5
  t[#t+1] = 135.5
  t[#t+1] = 136.5
  t[#t+1] = 137.5
  t[#t+1] = 138.5
  t[#t+1] = 139.5
  t[#t+1] = 140.5
  t[#t+1] = 141.5
  t[#t+1] = 142.5
  t[#t+1] = 143.5
  t[#t+1] = 144.5
  t[#t+1] = 145.5
  t[#t+1] = 146.5
  t[#t+1] = 147.5
  t[#t+1] = 148.5
  t[#t+1] = 149.5
  t[#t+1] = 150.5
  t[#t+1] = 151.5
  t[#t+1] = 152.5
  t[#t+1] = 153.5
  t[#t+1] = 154.5
  t[#t+1] = 155.5
  t[#t+1] = 156.5
  t[#t+1] = 157.5
  t[#t+1] = 158.5
  t[#t+1] = 159.5
  t[#t+1] = 160.5
  t[#t+1] = 161.5
  t[#t+1] = 162.5
  t[#t+1] = 163.5
  t[#t+1] = 164.5
  t[#t+1] = 165.5
  t[#t+1] = 166.5
  t[#t+1] = 167.5
  t[#t+1] = 168.5
  t[#t+1] = 169.5
  t[#t+1] = 170.5
  t[#t+1] = 171.5
  t[#t+1] = 172.5
  t[#t+1] = 173.5
  t[#t+1] = 174.5
  t[#t+1] = 175.5
  t[#t+1] = 176.5
  t[#t+1] = 177.5
  t[#t+1] = 178.5
  t[#t+1] = 179.5
  t[#t+1] = 180.5
  t[#t+1] = 181.5
  t[#t+1] = 182.5
  t[#t+1] = 183.5
  t[#t+1] = 184.5
  t[#t+1] = 185.5
  t[#t+1] = 186.5
  t[#t+1] = 187.5
  t[#t+1] = 188.5
  t[#t+1] = 189.5
  t[#t+1] = 190.5
  t[#t+1] = 191.5
  t[#t+1] = 192.5
  t[#t+1] = 193.5
  t[#t+1] = 194.5
  t[#t+1] = 195.5
  t[#t+1] = 196.5
  t[#t+1] = 197.5
  t[#t+1] = 198.5
  t[#t+1] = 199.5
  t[#t+1] = 200.5
  t[#t+1] = 201.5
  t[#t+1] = 202.5
  t[#t+1] = 203.5
  t[#t+1] = 204.5
  t[#t+1] = 205.5
  t[#t+1] = 206.5
  t[#t+1] = 207.5
  t[#t+1] = 208.5
  t[#t+1] = 209.5
  t[#t+1] = 210.5
  t[#t+1] = 211.5
  t[#t+1] = 212.5
  t[#t+1] = 213.5
  t[#t+1] = 214.5
  t[#t+1] = 215.5
  t[#t+1] = 216.5
  t[#t+1] = 217.5
  t[#t+1] = 218.5
  t[#t+1] = 219.5
  t[#t+1] = 220.5
  t[#t+1] = 221.5
  t[#t+1] = 222.5
  t[#t+1] = 223.5
  t[#t+1] = 224.5
  t[#t+1] = 225.5
  t[#t+1] = 226.5
  t[#t+1] = 227.5
  t[#t+1] = 228.5
  t[#t+1] = 229.5
  t[#t+1] = 230.5
  t[#t+1] = 231.5
  t[#t+1] = 232.5
  t[#t+1] = 233.5
  t[#t+1] = 234.5
  t[#t+1] = 235.5
  t[#t+1] = 236.5
  t[#t+1] = 237.5
  t[#t+1] = 238.5
  t[#t+1] = 239.5
  t[#t+1] = 240.5
  t[#t+1] = 241.5
  t[#t+1] = 242.5
  t[#t+1] = 243.5
  t[#t+1] = 244.5
  t[#t+1] = 245.5
  t[#t+1] = 246.5
  t[#t+1] = 247.5
  t[#t+1] = 248.5
  t[#t+1] = 249.5
  t[#t+1] = 250.5
  t[#t+1] = 251.5
  t[#t+1] = 252.5
  t[#t+1] = 253.5
  t[#t+1] = 254.5
  t[#t+1] = 255.5
  t[#t+1] = 256.5
  t[#t+1] = 257.5
  t[#t+1] = 258.5
  t[#t+1] = 259.5
  t[#t+1] = 260.5
  t[#t+1] = 261.5
  t[#t+1] = 262.5
  t[#t+1] = 263.5
  t[#t+1] = 264.5
  t[#t+1] = 265.5
  t[#t+1] = 266.5
  t[#t+1] = 267.5
  t[#t+1] = 268.5
  t[#t+1] = 269.5
  t[#t+1] = 270.5
  t[#t+1] = 271.5
  t[#t+1] = 272.5
  t[#t+1] = 273.5
  t[#t+1] = 274.5
  t[#t+1] = 275.5
  t[#t+1] = 276.5
  t[#t+1] = 277.5
  t[#t+1] = 278.5
  t[#t+1] = 279.5
  t[#t+1] = 280.5
  t[#t+1] = 281.5
  t[#t+1] = 282.5
  t[#t+1] = 283.5
  t[#t+1] = 284.5
  t[#t+1] = 285.5
  t[#t+1] = 286.5
  t[#t+1] = 287.5
  t[#t+1] = 288.5
  t[#t+1] = 289.5
  t[#t+1] = 290.5
  t[#t+1] = 291.5
  t[#t+1] = 292.5
  t[#t+1] = 293.5
  t[#t+1] = 294.5
  t[#t+1] = 295.5
  t[#t+1] = 296.5
  t[#t+1] = 297.5
  t[#t+1] = 298.5
  t[#t+1] = 299.5
  local a = x + 1000.25; a -= 1001.5; a *= 3.25; a /= 0.3; a %= 7.75; a ^= 1.5
  print(a, x and 'kk1', y or 'kk2', y or 12345.5, x == 77777.5, x ~= 'zz9', #t, t[1], t[300])
  t.zz1 = 'qq1'; print(t.zz1, math.floor(999.75), string.len('qq2'))
  local d = {zz1=1, zz2='qq3', zz3=true, zz4=x}
  print(d.zz1, d.zz2, d.zz3, d.zz4)
  x ..= 'tail1'
  print(x)
end
f(2, nil)
f(3, 4)
--@ values-j1_nested_target
local log = {}
local function mk(name, t) return function() log[#log+1] = name return t end end
local function f(n)
  local root = {b={c={1,2,3}}}
  local ga = mk("ga", root)
  local ix = mk("ix", 2)
  local val = mk("val", 10)
  ga().b.c[ix()] += val()
  ga().b.c[ix()] ..= val()
  ga().b.c[1] *= n
  ga().b.d = val()
  ga().b.d, ga().b.c[ix()], ga().b = val(), val(), ga().b
  print(table.concat(log, ","), root.b.c[1], root.b.c[2], root.b.d)
  local t, u = {x=1}, {x=2}
  t, t.x = u, 100
  print(t.x, u.x)
  t.x, t = 200, {x=3}
  print(t.x, u.x)
  local a = {[1]="one"}
  local a0 = a
  a[1], a = a, a[1]
  print(a, a0[1] == a0)
  local i = 1
  local arr = {1,2,3,4}
  arr[i], i, arr[i] = 10, 3, 20
  print(arr[1], arr[2], arr[3], i)
  local x, y = 1, 2
  local p = {}
  x, p[x], y, G3, p[y], x = y, x, x, y, x, p
  print(type(x), p[1], p[2], y, G3)
end
f(3)
--@ values-j2_extra_values
local c = 0
local function s(x) c += 1; print("s", x, c); return x, x + 1 end
local function f(a, t)
  local x = s(1), s(2), s(3)
  local y = a, s(4)
  local z, w = a, 2, s(5), t.k, t[a], a + 1, {s(6)}
  print(x, y, z, w)
  x = s(7), s(8)
  x, y = s(9), s(10), s(11)
  x = a, t.zz
  print(x, y)
  t.p = s(12), s(13)
  t.q, t.r = s(14)
  t.u, t.v, t.w = s(15), s(16)
  print(t.p, t.q, t.r, t.u, t.v, t.w, c)
  local q = 1, nil, t.k, print
  print(q)
end
f(5, {k=1})
print(pcall(f, 5, {}))
--@ values-k1_fast
local function r2() return 3, 4 end
local function f(x, y, z, s)
  local a, b = math.abs(x)
  local c, d = math.modf(x + 0.5)
  local e, g = math.frexp(x)
  print(a, b, c, d, e, g)
  print(math.max(x, 5), math.max(5, x), math.min(x, y, z), math.max(x, r2()), math.max(r2()), math.abs(r2()))
  print(bit32.band(x, 0xff), bit32.band(x, y, z), bit32.extract(x, 1, 3), bit32.extract(x, y), bit32.bor(1, x), string.sub(s, 2), string.sub(s, x, y), string.byte(s, x))
  print(vector.create(x, y, z), vector.create(x, y), type(r2()), math.floor(x, r2()))
  math.abs(x); math.max(x, print("in")); select("#", x)
  local t = {math.modf(x)}
  local u = {math.abs(x), math.frexp(y)}
  print(#t, #u, select("#", math.modf(x)), select("#", math.abs(x)))
  print(xpcall(function(p, q) return p + q end, print, x, y))
  print(pcall(math.abs, x), pcall(r2))
  local o1, o2, o3, o4 = pcall(r2)
  print(o1, o2, o3, o4)
  print(math.abs(math.abs(x)) + math.max(math.min(x, y), z))
  local v = math.pow(x, 2) + math.fmod(y, 3) + math.atan2(x, y) + math.ldexp(x, 2)
  print(string.format("%.6f", v), rawlen(s), typeof(s), tostring(nil), assert(x, y, z))
  return math.modf(x)
end
print(f(2, 7, 1, "hello"))
--@ values-n2_longctor_hash
local function r(n) return n, n + 1 end
local function f(a)
  local t = {a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,a, k1=1, a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,a, k2=a, a, [50]=a, r(a)}
  print(#t, t[1], t[16], t[17], t[32], t[33], t[34], t[35], t[36], t.k1, t.k2, t[50])
  local u = {r(a), a,a,a,a,a,a,a,a,a,a,a,a,a,a,a, r(a), (r(a))}
  print(#u, u[1], u[2], u[16], u[17], u[18], u[19])
  local v = {[1]=a, [2]=a, [3]=a, 9}
  print(#v, v[1], v[2], v[3])
  local w = {10, [1]=a}
  local x = {[1]=a, 10}
  local y = {nil, nil, a}
  local z = {a, nil}
  print(w[1], x[1], #y, y[3], #z, #{r(a), nil}, #{nil, r(a)})
end
f(5)
