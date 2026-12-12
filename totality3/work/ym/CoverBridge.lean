/-
  ym/CoverBridge — T45, B1q: the bounds that join the two covers. For 1/2 ≤ t ≤ 2 and S = 2^300 the hypotheses of
  TMCoverAll.cover_mid hold: S/2 ≤ S·t and S·t ≤ 2S. Lean 4 core only, no axioms.
-/
import ym.CertCover

namespace CoverBridge

open YMChain SU2Char CertCover

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- a ≤ (a·2)·t when 1/2 ≤ t. -/
theorem half_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : Nat) (t : R) (ht : O.le (rat K O F 1 2) t) :
    O.le (cN K a) (K.mul (cN K (a * 2)) t) := by
  have e : K.mul (rat K O F 1 2) (cN K (a * 2)) = cN K a := by
    rw [SU2CharExp.cN_mul K a 2, K.mul_comm (cN K a), ← K.mul_assoc, rat_eq K O F h1 h10 1 2 (by decide),
      SU2CharExp.cN_one K, K.one_mul]
  have := O.mul_le_mul_right _ _ (cN K (a * 2)) ht (SU2CharExp.cN_nn K O h1 _)
  rw [e, K.mul_comm t] at this; exact this

/-- s·t ≤ s·2 when t ≤ 2. -/
theorem le_two (h1 : O.le K.zero K.one) (s : Nat) (t : R) (ht : O.le t (cN K 2)) :
    O.le (K.mul (cN K s) t) (cN K (s * 2)) := by
  have := O.mul_le_mul_right _ _ (cN K s) ht (SU2CharExp.cN_nn K O h1 _)
  rw [K.mul_comm t, K.mul_comm (cN K 2), ← SU2CharExp.cN_mul K s 2] at this; exact this

end CoverBridge

#print axioms CoverBridge.half_le
#print axioms CoverBridge.le_two
