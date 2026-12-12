/-
  ym/G61N2 — T45, G61a at the second level (all lengths): for X_k = (k+1)A_k with A ≥ 0 and the
  log-concavity minors e₀₁ = A₁² − A₀A₂, e₀₂ = A₁A₂ − A₀A₃, e₁₂ = A₂² − A₁A₃ nonnegative, and S = X⋆X,
    W₁W₃ S₂² ≥ W₂² S₁S₃   (W_n = C(n+3,3): 4·20 S₂² ≥ 100 S₁S₃),
  with the exact certificate  80S₂² − 100S₁S₃ = 1280A₁²e₀₁ + 320A₀A₁e₀₂ + 2880A₀²e₁₂  (Kamiak LP a3_lp61b).
  Lean 4 core only, no axioms.
-/
import ym.TripleE
import ym.RingZ

namespace G61N2

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem second_level (h1 : O.le K.zero K.one) (a0 a1 a2 a3 : R) (h0 : O.le K.zero a0) (ha1 : O.le K.zero a1)
    (e01 : O.le (K.mul a0 a2) (K.mul a1 a1)) (e02 : O.le (K.mul a0 a3) (K.mul a1 a2)) (e12 : O.le (K.mul a1 a3) (K.mul a2 a2)) :
    O.le (K.mul (cN K 100)
        (K.mul (K.mul (cN K 2) (K.mul a0 (K.mul (cN K 2) a1)))
          (K.add (K.mul (cN K 2) (K.mul a0 (K.mul (cN K 4) a3))) (K.mul (cN K 2) (K.mul (K.mul (cN K 2) a1) (K.mul (cN K 3) a2))))))
      (K.mul (cN K 80)
        (K.mul (K.add (K.mul (cN K 2) (K.mul a0 (K.mul (cN K 3) a2))) (K.mul (K.mul (cN K 2) a1) (K.mul (cN K 2) a1)))
          (K.add (K.mul (cN K 2) (K.mul a0 (K.mul (cN K 3) a2))) (K.mul (K.mul (cN K 2) a1) (K.mul (cN K 2) a1))))) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have sq : ∀ x : R, O.le K.zero (K.mul x x) := fun x => by
    cases O.le_total K.zero x with
    | inl h => exact O.mul_nonneg _ _ h h
    | inr h =>
      have hn : O.le K.zero (K.neg x) := by
        have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x))
        rw [show K.add x (K.neg x) = K.zero by lib_ring, show K.add K.zero (K.neg x) = K.neg x by lib_ring] at this
        exact this
      have := O.mul_nonneg _ _ hn hn
      rw [show K.mul (K.neg x) (K.neg x) = K.mul x x by lib_ring] at this; exact this
  -- three nonnegative pieces, written as  c·(big) ≥ c·(small)
  have t1 := O.mul_le_mul_right _ _ (K.mul (cN K 1280) (K.mul a1 a1)) e01 (O.mul_nonneg _ _ (nn _) (sq a1))
  have t2 := O.mul_le_mul_right _ _ (K.mul (cN K 320) (K.mul a0 a1)) e02 (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ h0 ha1))
  have t3 := O.mul_le_mul_right _ _ (K.mul (cN K 2880) (K.mul a0 a0)) e12 (O.mul_nonneg _ _ (nn _) (sq a0))
  have t := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) t3
  have u := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (cN K 100)
        (K.mul (K.mul (cN K 2) (K.mul a0 (K.mul (cN K 2) a1)))
          (K.add (K.mul (cN K 2) (K.mul a0 (K.mul (cN K 4) a3))) (K.mul (cN K 2) (K.mul (K.mul (cN K 2) a1) (K.mul (cN K 3) a2)))))))
  have w := O.add_le_add _ _ _ _ u (O.le_refl (K.neg (K.add (K.add (K.mul (K.mul a0 a2) (K.mul (cN K 1280) (K.mul a1 a1))) (K.mul (K.mul a0 a3) (K.mul (cN K 320) (K.mul a0 a1)))) (K.mul (K.mul a1 a3) (K.mul (cN K 2880) (K.mul a0 a0))))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · unfold cN; ring_z
  · unfold cN; ring_z

end G61N2

#print axioms G61N2.second_level
