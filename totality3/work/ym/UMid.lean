/-
  ym/UMid — T45, G56e-4b: the window ratio u(j) = W(j+1)/W(j) is nonincreasing as soon as a fixed value
  t = Q^{4j+2} separates two consecutive ratios:
      (B)  t·W(j) ≤ W(j+1)     and     (A)  W(j+2) ≤ t·W(j+1)     ⇒     W(j)·W(j+2) ≤ W(j+1)²
  (mid_ratio is the abstract form; win_mid specializes to the step-2 window sums DiagWin.Ew).
  Lean 4 core only, no axioms.
-/
import ym.DiagWin
import ym.N0CellC

namespace UMid

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- abstract separation: a, b ≥ 0, t·a ≤ b, c ≤ t·b ⇒ a·c ≤ b·b -/
theorem mid_ratio (a b c t : R) (ha : O.le K.zero a) (hb : O.le K.zero b)
    (hB : O.le (K.mul t a) b) (hA : O.le c (K.mul t b)) : O.le (K.mul a c) (K.mul b b) := by
  have x := N0CellC.mul_le_l K O _ _ a ha hA
  have z := O.mul_le_mul_right _ _ b hB hb
  refine O.le_trans _ _ _ x (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) z)
  lib_ring

/-- **window form**: with t = Q^{4j+2}, (B) at j and (A) at j+1 give W(j)·W(j+2) ≤ W(j+1)² -/
theorem win_mid (Q : R) (j n : Nat) (hW0 : O.le K.zero (DiagWin.Ew K Q j n)) (hW1 : O.le K.zero (DiagWin.Ew K Q (j + 1) n))
    (hB : O.le (K.mul (pwR K Q (4 * j + 2)) (DiagWin.Ew K Q j n)) (DiagWin.Ew K Q (j + 1) n))
    (hA : O.le (DiagWin.Ew K Q (j + 2) n) (K.mul (pwR K Q (4 * j + 2)) (DiagWin.Ew K Q (j + 1) n))) :
    O.le (K.mul (DiagWin.Ew K Q j n) (DiagWin.Ew K Q (j + 2) n))
      (K.mul (DiagWin.Ew K Q (j + 1) n) (DiagWin.Ew K Q (j + 1) n)) :=
  mid_ratio K O _ _ _ _ hW0 hW1 hB hA

end UMid

#print axioms UMid.mid_ratio
#print axioms UMid.win_mid
