/-
  lib/Tors11aTwo.lean — T46 shared library (G2240, for agent2 BSD (11a)): the 2-torsion of 11a over 𝔽_p.
  A point P = (x, y) of y² + y = x³ − x² − 10x − 20 has P = −P iff 2y + 1 = 0 (lib/WeierDom.two_tors, a₁ = 0, a₃ = 1),
  and then x is a root of 4x³ + b₂x² + 2b₄x + b₆ = 4x³ − 4x² − 40x − 79 (lib/WeierDom.two_tors_quartic).
    twoT p        the affine points of E(𝔽_p) with 2y + 1 ≡ 0
    cubRoots p    the roots of 4x³ − 4x² − 40x − 79 mod p
    two_counts    #E(𝔽_p)[2] − 1 = 0, 0, 0, 1, 1 for p = 2, 3, 5, 7, 13, matching the root counts for odd p:
                  E(𝔽_p) ≅ ℤ/5 has no 2-torsion for p = 2, 3, 5, and for p = 7, 13 (#E = 10) there is exactly one point of order 2
                  ((1, 3) mod 7 and (2, 6) mod 13), so E(𝔽_p) ≅ ℤ/10 there.
  Lean 4 core only, decided, no axioms.
-/
import lib.Tors11aFp

namespace LibTors11aTwo
open LibQuat11Points LibTors11aFp

def twoT (p : Nat) : List (Nat × Nat) := (affL p).filter (fun P => Nat.beq ((2 * P.2 + 1) % p) 0)

def cubRoots (p : Nat) : List Nat :=
  (rangeN p).filter (fun x => decide ((4 * (x : Int) * x * x - 4 * x * x - 40 * x - 79) % (p : Int) = 0))

/-- **2-torsion counts** of E(𝔽_p): none for p = 2, 3, 5; exactly one point of order 2 for p = 7, 13. -/
theorem two_counts : (twoT 2).length = 0 ∧ (twoT 3).length = 0 ∧ (twoT 5).length = 0 ∧
    twoT 7 = [(1, 3)] ∧ twoT 13 = [(2, 6)] := by decide

/-- the same count from the 2-division cubic 4x³ − 4x² − 40x − 79 (odd p) -/
theorem cubic_counts : (cubRoots 3).length = 0 ∧ (cubRoots 5).length = 0 ∧ cubRoots 7 = [1] ∧ cubRoots 13 = [2] := by
  decide

end LibTors11aTwo

#print axioms LibTors11aTwo.two_counts
#print axioms LibTors11aTwo.cubic_counts
