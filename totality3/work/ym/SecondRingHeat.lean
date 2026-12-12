/-
  ym/SecondRingHeat — T45, G45 (second ring, small Q, every truncation): for the heat list
  H_j = (j+1) Q^{2j(j+2)} with 0 ≤ Q ≤ 1, 16 Q⁶ ≤ 1 and 108 Q¹⁰ + 384 Q⁴ ≤ 64 (both hold for Q ≤ 0.63),
  the bond-moving coefficients c_n = C_n(L+2) satisfy, for every M,
    2 c₀ A² ≤ c₁ B²,   A = Σ_{j<M} c_j c_{j+1},  B = Σ_{j<M} c_j².
  Lean 4 core only, no axioms.
-/
import ym.SecondRingAll
import ym.SecondRingAlg2

namespace SecondRingHeat

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 16 Q⁶ ≤ 1 gives 8 H_{j+1} ≤ H_j -/
theorem hH_ratio8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one) (j : Nat) :
    O.le (K.mul (cN K 8) (hH K Q (j + 1))) (hH K Q j) := by
  unfold hH
  have eE : (j + 1) * (j + 1 + 2) + (j + 1) * (j + 1 + 2) = (j * (j + 2) + j * (j + 2)) + (6 + 4 * j) := by lib_nat
  rw [eE, GKS.pwR_add, show j + 1 + 1 = j + 2 from rfl]
  generalize hP : pwR K Q (j * (j + 2) + j * (j + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have hr := SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 (4 * j)
  have nj2 := SU2CharExp.cN_nn K O h1 (j + 2)
  have hcp : O.le K.zero (K.mul (cN K 8) (K.mul (cN K (j + 2)) P)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ nj2 hP0)
  have s1 := O.mul_le_mul_right _ _ _ hr hcp
  have s2 := O.mul_le_mul_right _ _ (K.mul (cN K (j + 2)) P) h16 (O.mul_nonneg _ _ nj2 hP0)
  have m := SU2CharExp.cN_mono K O h1 (j + 2) (2 * (j + 1)) (by
    show j + 2 ≤ 2 * (j + 1)
    rw [show 2 * (j + 1) = (j + 2) + j by lib_nat]; exact Nat.le_add_right _ _)
  rw [SU2CharExp.cN_mul] at m
  have s3 := O.mul_le_mul_right _ _ P m hP0
  have s23 := O.le_trans _ _ _ s2 (by rw [show K.mul K.one (K.mul (cN K (j + 2)) P) = K.mul (cN K (j + 2)) P by lib_ring]; exact s3)
  have s12 := O.mul_le_mul_right _ _ (cN K 2) s1 (SU2CharExp.cN_nn K O h1 2)
  have fin := O.le_trans _ _ _ s12 (by
    rw [show K.mul (K.mul (pwR K Q 6) (K.mul (cN K 8) (K.mul (cN K (j + 2)) P))) (cN K 2)
        = K.mul (K.mul (cN K 16) (pwR K Q 6)) (K.mul (cN K (j + 2)) P) by unfold cN; lib_ring]; exact s23)
  rw [show K.mul (K.mul (pwR K Q (6 + 4 * j)) (K.mul (cN K 8) (K.mul (cN K (j + 2)) P))) (cN K 2)
      = K.mul (K.mul (cN K 8) (K.mul (cN K (j + 2)) (K.mul P (pwR K Q (6 + 4 * j))))) (cN K 2) by lib_ring,
    show K.mul (K.mul (cN K 2) (cN K (j + 1))) P = K.mul (K.mul (cN K (j + 1)) P) (cN K 2) by lib_ring] at fin
  exact O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 2) (GridQ.cN_pos K O h1 h10 1) fin

/-- c₀ ≥ H₀² = 1 -/
theorem c0_ge (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (L : Nat) :
    O.le K.one (C K (hH K Q) (L + 1) 0) := by
  rw [c0_eq, sumN_shift]
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (hH K Q 0) (hH K Q 0)))
    (sumN_nn K O (fun j => K.mul (hH K Q (j + 1)) (hH K Q (j + 1)))
      (fun j => O.mul_nonneg _ _ (hH_nn K O h1 Q hQ0 _) (hH_nn K O h1 Q hQ0 _)) L)
  rw [show K.add (K.mul (hH K Q 0) (hH K Q 0)) K.zero = K.one by
    unfold hH; rw [show pwR K Q (0 * (0 + 2) + 0 * (0 + 2)) = K.one from rfl]; unfold cN; lib_ring] at this
  exact this

/-- **G45: second ring for the heat list, every truncation L + 2 and every M** -/
theorem heat_second_ring (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (h16 : O.le (K.mul (cN K 16) (pwR K Q 6)) K.one)
    (hq : O.le (K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4))) (cN K 64)) (L M : Nat) :
    O.le (K.mul (cN K 2) (K.mul (C K (hH K Q) (L + 2) 0)
        (K.mul (SecondRingAlg2.A K (C K (hH K Q) (L + 2)) M) (SecondRingAlg2.A K (C K (hH K Q) (L + 2)) M))))
      (K.mul (C K (hH K Q) (L + 2) 1)
        (K.mul (SecondRingAlg2.B K (C K (hH K Q) (L + 2)) M) (SecondRingAlg2.B K (C K (hH K Q) (L + 2)) M))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have hr8 := hH_ratio8 K O h1 h10 Q hQ0 hQ1 h16
  -- 128 Q⁶ ≤ 9
  have h128 : O.le (K.mul (cN K 128) (pwR K Q 6)) (cN K 9) := by
    have t := O.mul_le_mul_right _ _ (cN K 8) h16 (SU2CharExp.cN_nn K O h1 8)
    rw [show K.mul (K.mul (cN K 16) (pwR K Q 6)) (cN K 8) = K.mul (cN K 128) (pwR K Q 6) by unfold cN; lib_ring,
      K.one_mul] at t
    exact O.le_trans _ _ _ t (SU2CharExp.cN_mono K O h1 8 9 (Nat.le_succ 8))
  have c0n : C K (hH K Q) (L + 2) 0 ≠ K.zero := fun e => by
    have := c0_ge K O h1 Q hQ0 (L + 1)
    rw [e] at this
    exact h10 (O.le_antisymm _ _ this h1)
  exact SecondRingAlg2.alg_full K O h1 h10 (C K (hH K Q) (L + 2))
    (fun n => SecondRingA1.C_nn K O h1 (hH K Q) hHn (L + 2) n) c0n
    (fun j => SecondRingA1.heat_a1 K O h1 h10 Q hQ0 hQ1 h128 hq L j)
    (SecondRingAll.shift_all K O h1 h10 (hH K Q) hHn hr8 1 (L + 2))
    (SecondRingAll.shift_all K O h1 h10 (hH K Q) hHn hr8 0 (L + 2)) M

end SecondRingHeat

#print axioms SecondRingHeat.hH_ratio8
#print axioms SecondRingHeat.c0_ge
#print axioms SecondRingHeat.heat_second_ring
