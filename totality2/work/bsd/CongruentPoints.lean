/-
  bsd/CongruentPoints.lean — T39 cycle 90: rational points on y² = x³ − n²x for the 32 squarefree n ≤ 200 of
  analytic rank 1 whose generators lie beyond naive height 60, found on the 2-descent quartics
  (numeric_bsd.py cfill) and checked here by rfl.

  x = a/b², y = c/b³:  c² + n²ab⁴ = a³ (x > 0)  or  c² + a³ = n²ab⁴ (x = −a/b² < 0).  b > 1 (x not an
  integer, except where noted), so by Nagell–Lutz (cited) the point has infinite order and n is congruent.
  With the computed L′(E_n,1), Ω and ĥ(P): #Ш_an = 1 for every one (NUMERIC_BSD_CONGRUENT_FILL.jsonl).
-/
namespace CongruentPoints

def pos (n a b c : Nat) : Bool := Nat.beq (c * c + n * n * a * (b * b * b * b)) (a * a * a)
def neg (n a b c : Nat) : Bool := Nat.beq (c * c + a * a * a) (n * n * a * (b * b * b * b))

theorem point_101 : pos 101 4516224269881 63050 9559609645758946779 = true := rfl
theorem point_109 : pos 109 297025 42 123384185 = true := rfl
theorem point_119 : pos 119 169 1 1560 = true := rfl  -- integral x
theorem point_133 : pos 133 1792252 87 1985131610 = true := rfl
theorem point_134 : neg 134 4141442 177 1398696488 = true := rfl
theorem point_143 : pos 143 1338649 95 411341268 = true := rfl
theorem point_149 : neg 149 56644 25 17592246 = true := rfl
theorem point_151 : pos 151 151321 23 49994280 = true := rfl
theorem point_158 : pos 158 2695842 49 4382264160 = true := rfl
theorem point_159 : neg 159 65025 29 29795220 = true := rfl
theorem point_167 : pos 167 118669915225 25871 13731952942771560 = true := rfl
theorem point_181 : pos 181 556368301801 34950 380821752178542701 = true := rfl
theorem point_182 : pos 182 31213 3 5506865 = true := rfl
theorem point_183 : neg 183 1368900 541 62645458590 = true := rfl
theorem point_23 : pos 23 42025 17 8506680 = true := rfl
theorem point_29 : pos 29 142129 70 1082367 = true := rfl
theorem point_31 : pos 31 1681 7 29520 = true := rfl
theorem point_37 : neg 37 1764 145 32672766 = true := rfl
theorem point_38 : pos 38 58482 31 11046600 = true := rfl
theorem point_47 : pos 47 16851025 511 47401321680 = true := rfl
theorem point_53 : pos 53 99278557225 34034 24583549770420915 = true := rfl
theorem point_61 : pos 61 736851025 3198 10643776627535 = true := rfl
theorem point_62 : pos 62 124002 23 42110880 = true := rfl
theorem point_69 : pos 69 1083 1 35568 = true := rfl  -- integral x
theorem point_71 : pos 71 3721 7 80520 = true := rfl
theorem point_77 : pos 77 216832 53 7114800 = true := rfl
theorem point_79 : pos 79 335952241 161 6157554234000 = true := rfl
theorem point_86 : pos 86 33282 17 4038216 = true := rfl
theorem point_87 : pos 87 525625 77 73251100 = true := rfl
theorem point_93 : pos 93 141267 37 23006340 = true := rfl
theorem point_94 : pos 94 29282 17 1870176 = true := rfl
theorem point_95 : pos 95 7225 2 613275 = true := rfl
theorem point_199 : pos 199 14207630028601 262001 14721540674529048360 = true := rfl  -- M, e ≤ 5000 search (cycle 93)

end CongruentPoints

#print axioms CongruentPoints.point_101
#print axioms CongruentPoints.point_109
#print axioms CongruentPoints.point_119
#print axioms CongruentPoints.point_133
#print axioms CongruentPoints.point_134
#print axioms CongruentPoints.point_143
#print axioms CongruentPoints.point_149
#print axioms CongruentPoints.point_151
#print axioms CongruentPoints.point_158
#print axioms CongruentPoints.point_159
#print axioms CongruentPoints.point_167
#print axioms CongruentPoints.point_181
#print axioms CongruentPoints.point_182
#print axioms CongruentPoints.point_183
#print axioms CongruentPoints.point_23
#print axioms CongruentPoints.point_29
#print axioms CongruentPoints.point_31
#print axioms CongruentPoints.point_37
#print axioms CongruentPoints.point_38
#print axioms CongruentPoints.point_47
#print axioms CongruentPoints.point_53
#print axioms CongruentPoints.point_61
#print axioms CongruentPoints.point_62
#print axioms CongruentPoints.point_69
#print axioms CongruentPoints.point_71
#print axioms CongruentPoints.point_77
#print axioms CongruentPoints.point_79
#print axioms CongruentPoints.point_86
#print axioms CongruentPoints.point_87
#print axioms CongruentPoints.point_93
#print axioms CongruentPoints.point_94
#print axioms CongruentPoints.point_95
#print axioms CongruentPoints.point_199
