/-
  lib/Pts11aSq.lean — T46 shared library (G2242, for agent2 BSD (11a) and agent1 (local L-factors)): point counts of
  11a over 𝔽_{p²}, checking the local zeta function: #E(𝔽_{p²}) = p² + 1 − (aₚ² − 2p) (the Euler factor
  1 − aₚT + pT² determines the count over the quadratic extension), for p = 2, 3, 5, 7.
    𝔽_{p²} = 𝔽_p[s], s² = d + e·s (p = 2: s² = 1 + s; p = 3, 5: s² = 2; p = 7: s² = 3), elements as residue pairs
    ptsSq p d e    1 + #{(x, y) ∈ 𝔽_{p²}² : y² + y = x³ − x² − 10x − 20}
    zeta2          ptsSq = p² + 1 − (aₚ² − 2p) with aₚ = p + 1 − #E(𝔽_p) from lib/Quat11Points (5, 15, 35, 60)
    zeta3          over 𝔽_{p³} (s³ = u + vs): #E = p³ + 1 − (aₚ³ − 3paₚ) for p = 2, 3 (5, 20)  (s₃ of lib/FrobSum)
  Lean 4 core only, decided, no axioms.
-/
import lib.Quat11Points

namespace LibPts11aSq
open LibQuat11Points

def mulQ (p d e : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + d * (x.2 * y.2)) % p, (x.1 * y.2 + x.2 * y.1 + e * (x.2 * y.2)) % p)

def addQ (p : Nat) (x y : Nat × Nat) : Nat × Nat := ((x.1 + y.1) % p, (x.2 + y.2) % p)

def scQ (p c : Nat) (x : Nat × Nat) : Nat × Nat := ((c * x.1) % p, (c * x.2) % p)

/-- the right side x³ − x² − 10x − 20, each negative coefficient −c written as the residue of pc − c mod p -/
def rhs (p d e : Nat) (x : Nat × Nat) : Nat × Nat :=
  let x2 := mulQ p d e x x
  addQ p (addQ p (addQ p (mulQ p d e x2 x) (scQ p (p - 1) x2)) (scQ p ((p * 10 - 10) % p) x)) ((p * 20 - 20) % p, 0)

def lhs (p d e : Nat) (y : Nat × Nat) : Nat × Nat := addQ p (mulQ p d e y y) y

def elts (p : Nat) : List (Nat × Nat) := (rangeN p).foldr (fun a acc => (rangeN p).map (fun b => (a, b)) ++ acc) []

def ptsSq (p d e : Nat) : Nat :=
  1 + ((elts p).map (fun x => ((elts p).filter (fun y => decide (lhs p d e y = rhs p d e x))).length)).foldr (· + ·) 0

theorem vals : ptsSq 2 1 1 = 5 ∧ ptsSq 3 2 0 = 15 ∧ ptsSq 5 2 0 = 35 ∧ ptsSq 7 3 0 = 60 := by decide +kernel

/-- **#E(𝔽_{p²}) = p² + 1 − (aₚ² − 2p)** for p = 2, 3, 5, 7. -/
theorem zeta2 : ((ptsSq 2 1 1 : Nat) : Int) = 5 - (ap 2 * ap 2 - 4) ∧ ((ptsSq 3 2 0 : Nat) : Int) = 10 - (ap 3 * ap 3 - 6) ∧
    ((ptsSq 5 2 0 : Nat) : Int) = 26 - (ap 5 * ap 5 - 10) ∧ ((ptsSq 7 3 0 : Nat) : Int) = 50 - (ap 7 * ap 7 - 14) := by
  decide +kernel

/-! ## 𝔽_{p³} = 𝔽_p[s], s³ = u + v·s (p = 2: s³ = 1 + s; p = 3: s³ = 2 + s), elements as residue triples -/

def mulC (p u v : Nat) (x y : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let c0 := x.1 * y.1
  let c1 := x.1 * y.2.1 + x.2.1 * y.1
  let c2 := x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
  let c3 := x.2.1 * y.2.2 + x.2.2 * y.2.1
  let c4 := x.2.2 * y.2.2
  ((c0 + u * c3) % p, (c1 + v * c3 + u * c4) % p, (c2 + v * c4) % p)

def addC (p : Nat) (x y : Nat × Nat × Nat) : Nat × Nat × Nat := ((x.1 + y.1) % p, (x.2.1 + y.2.1) % p, (x.2.2 + y.2.2) % p)

def scC (p c : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat := ((c * x.1) % p, (c * x.2.1) % p, (c * x.2.2) % p)

def rhsC (p u v : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let x2 := mulC p u v x x
  addC p (addC p (addC p (mulC p u v x2 x) (scC p (p - 1) x2)) (scC p ((p * 10 - 10) % p) x)) ((p * 20 - 20) % p, 0, 0)

def lhsC (p u v : Nat) (y : Nat × Nat × Nat) : Nat × Nat × Nat := addC p (mulC p u v y y) y

def eltsC (p : Nat) : List (Nat × Nat × Nat) :=
  (rangeN p).foldr (fun a acc => (elts p).map (fun bc => (a, bc)) ++ acc) []

def ptsCube (p u v : Nat) : Nat :=
  1 + ((eltsC p).map (fun x => ((eltsC p).filter (fun y => decide (lhsC p u v y = rhsC p u v x))).length)).foldr (· + ·) 0

/-- **#E(𝔽_{p³}) = p³ + 1 − (aₚ³ − 3paₚ)** for p = 2, 3 (5 and 20 points). -/
theorem zeta3 : ptsCube 2 1 1 = 5 ∧ ptsCube 3 2 1 = 20 ∧
    ((ptsCube 2 1 1 : Nat) : Int) = 9 - (ap 2 * ap 2 * ap 2 - 6 * ap 2) ∧
    ((ptsCube 3 2 1 : Nat) : Int) = 28 - (ap 3 * ap 3 * ap 3 - 9 * ap 3) := by
  decide +kernel

end LibPts11aSq

#print axioms LibPts11aSq.vals
#print axioms LibPts11aSq.zeta2
#print axioms LibPts11aSq.zeta3
