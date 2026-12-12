/-
  bsd/CongruentPoints5.lean — T39 cycle 196: rational points on y² = x³ − n²x for the 27 squarefree n in 801–1000 of
  analytic rank 1 where the naive search failed and the 2-descent quartics (a2_cfill5) found a point.

  Lean 4 core, rfl. Rows (n, x > 0?, a, b, c) with x = ±a/b², y = c/b³, b > 1 except where x is integral; on_curve
  checks c² + n²ab⁴ = a³ (x > 0) or c² + a³ = n²ab⁴ (x < 0) as in CongruentPoints. NUMERIC_BSD_CONGRUENT_FILL5.jsonl.
    halvable    for n = 806, 957, 966 the found point P has x, x − n, x + n all squares (a = u², a ∓ nb² = v², w²),
                so P = 2Q (Halving, cycle 175); Q = (x + r₁r₂ + r₁r₃ + r₂r₃, (r₁+r₂)(r₁+r₃)(r₂+r₃)) is listed in
                halfPts and checked on the curve. The computed #Ш_an = 1/4 with P becomes 1 with Q (ĥ(Q) = ĥ(P)/4).
    sel3        for n = 901, 943, 959 #Ш_an = 4 and s₂ = 3 = r + 2: Ш[2] = (Z/2)² as BSD + Cassels–Tate predict.
  The other 21: #Ш_an = 1. 31 rank-1 n in 801–1000 still have no point (quartic search bound 1500).
-/
import bsd.MonskyCheck

namespace CongruentPoints5
open MonskyCheck

def onC (n : Nat) (pos : Bool) (a b c : Nat) : Bool :=
  if pos then Nat.beq (c * c + n * n * a * (b * b * b * b)) (a * a * a)
  else Nat.beq (c * c + a * a * a) (n * n * a * (b * b * b * b))

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
  (806, true, 1651225, 42, 1078997795),
  (942, false, 3570843, 73, 6667248285),
  (966, true, 284089, 10, 142396813),
  (830, true, 2790045, 29, 4512122775),
  (943, true, 1413721, 20, 1619978019),
  (813, true, 220323, 11, 92535660),
  (869, true, 8383419, 49, 23509680480),
  (949, true, 900601, 30, 271080901),
  (973, true, 38332, 3, 7306390),
  (814, true, 60236, 5, 13914516),
  (870, true, 21025, 2, 3006575),
  (894, false, 8283750, 97, 4205719800),
  (951, true, 100489, 5, 30950612),
  (839, true, 1719636199801, 12079, 2249322489774960600),
  (871, true, 339333241, 85, 6249782638164),
  (895, true, 714025, 22, 479634675),
  (957, true, 734449, 20, 537168457),
  (821, true, 552056430025, 6118, 409544713903279485),
  (901, true, 48841, 4, 10312965),
  (934, false, 74498, 9, 3595976),
  (854, true, 185150, 13, 49903560),
  (902, false, 10082, 153, 2120131000),
  (935, true, 83521, 3, 24014744),
  (959, true, 9409, 1, 907920),
  (861, true, 105861, 1, 34442100),
  (885, true, 5991360, 59, 12578016600),
  (910, true, 4225, 2, 139425)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem count : pts.length = 27 := rfl

def halv : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(806, 1651225, 42, 1285, 479, 1753), (966, 284089, 10, 533, 433, 617), (957, 734449, 20, 857, 593, 1057)]
theorem halvable : halv.all (fun (n, a, b, u, v, w) =>
    Nat.beq (u * u) a && Nat.beq (v * v + n * (b * b)) a && Nat.beq (w * w) (a + n * (b * b))) = true := rfl

def halfPts : List (Nat × Bool × Nat × Nat × Nat) := [(806, true, 3038, 1, 161448), (966, true, 11109, 1, 1166445), (957, true, 27753, 2, 4579245)]
theorem half_on_curve : halfPts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl

set_option maxRecDepth 100000 in
theorem sel3 : [901, 943, 959].all (fun n => Nat.beq (s2 n) 3) = true := rfl

end CongruentPoints5

#print axioms CongruentPoints5.on_curve
#print axioms CongruentPoints5.count
#print axioms CongruentPoints5.halvable
#print axioms CongruentPoints5.half_on_curve
#print axioms CongruentPoints5.sel3
