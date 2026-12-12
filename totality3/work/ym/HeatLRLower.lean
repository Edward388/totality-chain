/-
  ym/HeatLRLower — T45, G44a in its original form (small Q): for the heat product coefficients C_n(L),
  0 ≤ Q ≤ 3/5, q ≥ 0 with 2C₀q³ ≤ C₁, q³ ≤ 2Q⁶, 5q² ≤ 8Q⁴, and every n with n + 1 < 2L,
    C_n(L) ≥ (n+1) q^{n(n+2)} C₀(L).
  (Telescoping HeatAssemble.heat_monotone.) Lean 4 core only, no axioms.
-/
import ym.HeatAssemble

namespace HeatLRLower

open YMChain LinkIntegral SU2Char SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem lower (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q q : R) (hQ0 : O.le K.zero Q)
    (h5 : O.le (K.mul (cN K 5) Q) (cN K 3)) (hq0 : O.le K.zero q)
    (hq3 : O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)))
    (hq2 : O.le (K.mul (cN K 5) (K.mul q q)) (K.mul (cN K 8) (pwR K Q 4))) (L : Nat)
    (hc1 : O.le (K.mul (K.mul (cN K 2) (C K (hH K Q) L 0)) (pwR K q 3)) (C K (hH K Q) L 1)) :
    ∀ n, n + 1 < L + L →
      O.le (K.mul (cN K (n + 1)) (K.mul (pwR K q (n * (n + 2))) (C K (hH K Q) L 0))) (C K (hH K Q) L n)
  | 0, _ => by
    show O.le (K.mul (cN K 1) (K.mul K.one (C K (hH K Q) L 0))) _
    rw [show K.mul (cN K 1) (K.mul K.one (C K (hH K Q) L 0)) = C K (hH K Q) L 0 by unfold cN; lib_ring]
    exact O.le_refl _
  | 1, _ => by
    rw [show K.mul (cN K (1 + 1)) (K.mul (pwR K q (1 * (1 + 2))) (C K (hH K Q) L 0))
      = K.mul (K.mul (cN K 2) (C K (hH K Q) L 0)) (pwR K q 3) by rw [show 1 * (1 + 2) = 3 from rfl]; unfold cN; lib_ring]
    exact hc1
  | n + 2, h => by
    have ih := lower h1 h10 Q q hQ0 h5 hq0 hq3 hq2 L hc1 (n + 1) (Nat.lt_of_succ_lt h)
    have mono := HeatAssemble.heat_monotone K O Q q h1 h10 hQ0 h5 hq0 hq3 hq2 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) L
      (by rw [show n + 1 + 2 = n + 2 + 1 by lib_nat]; exact h)
    have pn := AreaLower.pw_nn K O q hq0 h1
    have s := O.mul_le_mul_right _ _ (K.mul (cN K (n + 1 + 2)) (pwR K q (3 + (n + 1) * 2))) ih
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pn _))
    rw [K.mul_comm (C K (hH K Q) L (n + 1)), show K.mul (K.mul (cN K (n + 1 + 2)) (pwR K q (3 + (n + 1) * 2))) (C K (hH K Q) L (n + 1)) = K.mul (cN K (n + 1 + 2)) (K.mul (pwR K q (3 + (n + 1) * 2)) (C K (hH K Q) L (n + 1))) by lib_ring] at s
    have t := O.le_trans _ _ _ s mono
    have ee : (n + 1) * (n + 1 + 2) + (3 + (n + 1) * 2) = (n + 2) * (n + 2 + 2) := by lib_nat
    rw [show K.mul (K.mul (cN K (n + 1 + 1)) (K.mul (pwR K q ((n + 1) * (n + 1 + 2))) (C K (hH K Q) L 0)))
          (K.mul (cN K (n + 1 + 2)) (pwR K q (3 + (n + 1) * 2)))
        = K.mul (K.mul (cN K (n + 2 + 1)) (K.mul (pwR K q ((n + 2) * (n + 2 + 2))) (C K (hH K Q) L 0))) (cN K (n + 1 + 1)) by
          rw [← ee, GKS.pwR_add K q ((n + 1) * (n + 1 + 2)) (3 + (n + 1) * 2), show n + 1 + 2 = n + 2 + 1 by lib_nat]; lib_ring,
      show K.mul (cN K (n + 1 + 1)) (C K (hH K Q) L (n + 1 + 1)) = K.mul (C K (hH K Q) L (n + 1 + 1)) (cN K (n + 1 + 1)) by lib_ring] at t
    exact O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 _) (GridQ.cN_pos K O h1 h10 (n + 1)) t

end HeatLRLower

#print axioms HeatLRLower.lower
