/-
  ym/HeatTail — T45, G44a3a (sharp tail of the heat list): for 0 ≤ Q ≤ 1 with 6Q¹⁰ ≤ 1,
    H_{m+1} ≤ 2Q^{4m+6} H_m   and   Σ_{i<d} H_{m+i} ≤ (1 + 3Q^{4m+6}) H_m   for every m, d.
  Lean 4 core only, no axioms.
-/
import ym.HeatLower

namespace HeatTail

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- H_{m+1} ≤ 2 Q^{4m+6} H_m -/
theorem ratio_m (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : Nat) :
    O.le (hH K Q (m + 1)) (K.mul (K.mul (cN K 2) (pwR K Q (4 * m + 6))) (hH K Q m)) := by
  unfold hH
  have eE : (m + 1) * (m + 1 + 2) + (m + 1) * (m + 1 + 2) = (m * (m + 2) + m * (m + 2)) + (4 * m + 6) := by lib_nat
  rw [eE, GKS.pwR_add, show m + 1 + 1 = m + 2 from rfl]
  generalize hP : pwR K Q (m * (m + 2) + m * (m + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have mm := SU2CharExp.cN_mono K O h1 (m + 2) (2 * (m + 1)) (by
    show m + 2 ≤ 2 * (m + 1)
    rw [show 2 * (m + 1) = (m + 2) + m by lib_nat]; exact Nat.le_add_right _ _)
  rw [SU2CharExp.cN_mul] at mm
  have s := O.mul_le_mul_right _ _ (K.mul P (pwR K Q (4 * m + 6))) mm
    (O.mul_nonneg _ _ hP0 (AreaLower.pw_nn K O Q hQ0 h1 _))
  rw [show K.mul (K.mul (cN K 2) (cN K (m + 1))) (K.mul P (pwR K Q (4 * m + 6)))
      = K.mul (K.mul (cN K 2) (pwR K Q (4 * m + 6))) (K.mul (cN K (m + 1)) P) by lib_ring] at s
  exact s

def tl (Q : R) (m : Nat) : Nat → R
  | 0 => K.zero
  | d + 1 => K.add (hH K Q m) (tl Q (m + 1) d)

theorem tl_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) : ∀ d m, O.le K.zero (tl K Q m d)
  | 0, _ => O.le_refl _
  | d + 1, m => by
    have := O.add_le_add _ _ _ _ (hH_nn K O h1 Q hQ0 m) (tl_nn h1 Q hQ0 d (m + 1))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

/-- **sharp tail**: Σ_{i<d} H_{m+i} ≤ (1 + 3Q^{4m+6}) H_m -/
theorem tail (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one) : ∀ d m,
    O.le (tl K Q m d) (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * m + 6)))) (hH K Q m))
  | 0, m => by
    show O.le K.zero _
    exact O.mul_nonneg _ _ (by
      have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (AreaLower.pw_nn K O Q hQ0 h1 (4 * m + 6)))
      rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this) (hH_nn K O h1 Q hQ0 m)
  | d + 1, m => by
    have ih := tail h1 Q hQ0 hQ1 h6 d (m + 1)
    have r := ratio_m K O h1 Q hQ0 m
    -- (1 + 3Q^{4m+10}) ≤ 3/2 ;  tail(m+1) ≤ (3/2)·2Q^{4m+6} H_m = 3 Q^{4m+6} H_m
    have q10 : O.le (pwR K Q (4 * (m + 1) + 6)) (pwR K Q 10) := by
      rw [show 4 * (m + 1) + 6 = 10 + 4 * m by lib_nat]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 10 (4 * m)
    have f : O.le (K.mul (cN K 2) (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * (m + 1) + 6))))) (cN K 3) := by
      have a := O.mul_le_mul_right _ _ (cN K 6) q10 (SU2CharExp.cN_nn K O h1 6)
      have b := O.le_trans _ _ _ a (by rw [K.mul_comm]; exact h6)
      have c := O.add_le_add _ _ _ _ (O.le_refl (cN K 2)) b
      rw [show K.add (cN K 2) (K.mul (pwR K Q (4 * (m + 1) + 6)) (cN K 6))
          = K.mul (cN K 2) (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * (m + 1) + 6)))) by unfold cN; lib_ring,
        show K.add (cN K 2) K.one = cN K 3 by unfold cN; lib_ring] at c
      exact c
    have fac0 : O.le K.zero (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * (m + 1) + 6)))) := by
      have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (AreaLower.pw_nn K O Q hQ0 h1 (4 * (m + 1) + 6)))
      rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    have s1 := O.mul_le_mul_right _ _ _ r fac0
    have pm0 := O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 (4 * m + 6)) (hH_nn K O h1 Q hQ0 m)
    have s2 := O.mul_le_mul_right _ _ (K.mul (pwR K Q (4 * m + 6)) (hH K Q m)) f pm0
    have t := O.le_trans _ _ _ ih (by rw [K.mul_comm]; exact s1)
    have t2 := O.le_trans _ _ _ t (by
      rw [show K.mul (K.mul (K.mul (cN K 2) (pwR K Q (4 * m + 6))) (hH K Q m)) (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * (m + 1) + 6))))
        = K.mul (K.mul (cN K 2) (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * (m + 1) + 6))))) (K.mul (pwR K Q (4 * m + 6)) (hH K Q m)) by lib_ring]
      exact s2)
    have := O.add_le_add _ _ _ _ (O.le_refl (hH K Q m)) t2
    show O.le (K.add (hH K Q m) (tl K Q (m + 1) d)) _
    rw [show K.add (hH K Q m) (K.mul (cN K 3) (K.mul (pwR K Q (4 * m + 6)) (hH K Q m)))
      = K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * m + 6)))) (hH K Q m) by lib_ring] at this
    exact this

end HeatTail

#print axioms HeatTail.ratio_m
#print axioms HeatTail.tl_nn
#print axioms HeatTail.tail
