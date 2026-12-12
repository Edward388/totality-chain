/-
  ym/CoverBridge2 — T45, B1q: integer bounds c ≤ t ≤ c' turned into the scaled hypotheses s·c ≤ s·t ≤ s·c' of the
  Taylor-model covers. Lean 4 core only, no axioms.
-/
import ym.SU2CharExp

namespace CoverBridge2

open YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ge_c (h1 : O.le K.zero K.one) (s c : Nat) (t : R) (ht : O.le (cN K c) t) :
    O.le (cN K (s * c)) (K.mul (cN K s) t) := by
  have := O.mul_le_mul_right _ _ (cN K s) ht (SU2CharExp.cN_nn K O h1 _)
  rw [K.mul_comm (cN K c), K.mul_comm t, ← SU2CharExp.cN_mul K s c] at this; exact this

theorem le_c (h1 : O.le K.zero K.one) (s c : Nat) (t : R) (ht : O.le t (cN K c)) :
    O.le (K.mul (cN K s) t) (cN K (s * c)) := by
  have := O.mul_le_mul_right _ _ (cN K s) ht (SU2CharExp.cN_nn K O h1 _)
  rw [K.mul_comm t, K.mul_comm (cN K c), ← SU2CharExp.cN_mul K s c] at this; exact this

end CoverBridge2

#print axioms CoverBridge2.ge_c
#print axioms CoverBridge2.le_c
