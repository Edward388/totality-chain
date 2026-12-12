/-
  ym/G61Base — T45, G61a at the first level (all lengths): for X_k = (k+1)A_k with A log-concave at k = 0
  (in division-free form 4X₀X₂ ≤ 3X₁²) and S = X⋆X (S₀ = X₀², S₁ = 2X₀X₁, S₂ = 2X₀X₂ + X₁²),
  the Liggett-type weighted log-concavity W₀W₂S₁² ≥ W₁²S₀S₂ (W_n = C(n+3,3): 1, 4, 10) holds:
    16 S₀ S₂ ≤ 10 S₁².
  The deficit is exactly 8X₀²(3X₁² − 4X₀X₂). Lean 4 core only, no axioms.
-/
import ym.TripleE

namespace G61Base

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem first_level (h1 : O.le K.zero K.one) (x0 x1 x2 : R)
    (hlc : O.le (K.mul (cN K 4) (K.mul x0 x2)) (K.mul (cN K 3) (K.mul x1 x1))) :
    O.le (K.mul (cN K 16) (K.mul (K.mul x0 x0) (K.add (K.mul (cN K 2) (K.mul x0 x2)) (K.mul x1 x1))))
      (K.mul (cN K 10) (K.mul (K.mul (cN K 2) (K.mul x0 x1)) (K.mul (cN K 2) (K.mul x0 x1)))) := by
  have x00 : O.le K.zero (K.mul x0 x0) := by
    cases O.le_total K.zero x0 with
    | inl h => exact O.mul_nonneg _ _ h h
    | inr h =>
      have hn : O.le K.zero (K.neg x0) := by
        have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x0))
        rw [show K.add x0 (K.neg x0) = K.zero by lib_ring, show K.add K.zero (K.neg x0) = K.neg x0 by lib_ring] at this
        exact this
      have := O.mul_nonneg _ _ hn hn
      rw [show K.mul (K.neg x0) (K.neg x0) = K.mul x0 x0 by lib_ring] at this; exact this
  have s := O.mul_le_mul_right _ _ (K.mul (cN K 8) (K.mul x0 x0)) hlc (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) x00)
  have t := O.add_le_add _ _ _ _ s (O.le_refl (K.mul (cN K 16) (K.mul (K.mul x0 x0) (K.mul x1 x1))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_))
  · unfold cN; lib_ring
  · unfold cN; lib_ring

end G61Base

#print axioms G61Base.first_level
