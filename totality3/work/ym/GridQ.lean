/-
  ym/GridQ — T45, G44 (middle range by certificates): tail control for the negative heat terms from any m₀:
  if 2(m₀+3) Q^{8m₀+16} ≤ m₀+1 then t_{m+1} ≤ t_m / 2 for all m ≥ m₀ (t = SmallQ.tN), hence Σ_{m ≥ m₀} t_m ≤ 2 t_{m₀}.
  Lean 4 core only, no axioms.
-/
import ym.SmallQ
import ym.Lambert

namespace GridQ

open YMChain LinkIntegral SU2Char SmallQ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- cancel a positive factor -/
theorem cancel (F : OField.OF K O) (c x y : R) (hc : O.le K.zero c) (hne : c ≠ K.zero) (h : O.le (K.mul c x) (K.mul c y)) : O.le x y := by
  have s := O.mul_le_mul_right _ _ _ h (F.inv_pos c hc hne)
  have i := F.mul_inv c hne
  rw [show K.mul (K.mul c x) (F.inv c) = K.mul (K.mul c (F.inv c)) x by lib_ring,
    show K.mul (K.mul c y) (F.inv c) = K.mul (K.mul c (F.inv c)) y by lib_ring, i, K.one_mul, K.one_mul] at s
  exact s

theorem cN_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) : cN K (n + 1) ≠ K.zero :=
  IdThmR.cN_pos K O h1 h10 n

/-- the ratio condition propagates from m₀ to every m ≥ m₀ -/
theorem cond_up (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (m0 : Nat) (H : O.le (K.mul (cN K (2 * (m0 + 3))) (pwR K Q (16 + 8 * m0))) (cN K (m0 + 1))) :
    ∀ j, O.le (K.mul (cN K (2 * (m0 + j + 3))) (pwR K Q (16 + 8 * (m0 + j)))) (cN K (m0 + j + 1)) := by
  intro j
  -- multiply target by (m0+1): (m0+1)·2(m+3)·Q^{..m} ≤ (m+1)·2(m0+3)·Q^{..m0} ≤ (m+1)(m0+1)
  refine cancel K O F (cN K (m0 + 1)) _ _ (SU2CharExp.cN_nn K O h1 _) (cN_pos K O h1 h10 m0) ?_
  have nat : (m0 + 1) * (2 * (m0 + j + 3)) ≤ (m0 + j + 1) * (2 * (m0 + 3)) := by
    rw [show (m0 + j + 1) * (2 * (m0 + 3)) = (m0 + 1) * (2 * (m0 + j + 3)) + 4 * j by lib_nat]; exact Nat.le_add_right _ _
  have c1 := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K (m0 + 1), SU2CharExp.cN_mul K (m0 + j + 1)] at c1
  have qm : O.le (pwR K Q (16 + 8 * (m0 + j))) (pwR K Q (16 + 8 * m0)) := by
    rw [show 16 + 8 * (m0 + j) = (16 + 8 * m0) + 8 * j by lib_nat]; exact pw_anti K O h1 Q hQ0 hQ1 _ _
  have nq := AreaLower.pw_nn K O Q hQ0 h1 (16 + 8 * (m0 + j))
  have s1 := O.mul_le_mul_right _ _ _ c1 nq
  have s2 := O.mul_le_mul_right _ _ _ qm (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (m0 + j + 1)) (SU2CharExp.cN_nn K O h1 (2 * (m0 + 3))))
  have s3 := O.mul_le_mul_right _ _ _ H (SU2CharExp.cN_nn K O h1 (m0 + j + 1))
  have l1 : K.mul (cN K (m0 + 1)) (K.mul (cN K (2 * (m0 + j + 3))) (pwR K Q (16 + 8 * (m0 + j))))
      = K.mul (K.mul (cN K (m0 + 1)) (cN K (2 * (m0 + j + 3)))) (pwR K Q (16 + 8 * (m0 + j))) := by lib_ring
  rw [l1]
  have e12 : K.mul (K.mul (cN K (m0 + j + 1)) (cN K (2 * (m0 + 3)))) (pwR K Q (16 + 8 * (m0 + j)))
      = K.mul (pwR K Q (16 + 8 * (m0 + j))) (K.mul (cN K (m0 + j + 1)) (cN K (2 * (m0 + 3)))) := by lib_ring
  have e23 : K.mul (pwR K Q (16 + 8 * m0)) (K.mul (cN K (m0 + j + 1)) (cN K (2 * (m0 + 3))))
      = K.mul (K.mul (cN K (2 * (m0 + 3))) (pwR K Q (16 + 8 * m0))) (cN K (m0 + j + 1)) := by lib_ring
  rw [e12] at s1; rw [e23] at s2
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 s3)

/-- halving from the condition at m -/
theorem ratio_c (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : Nat)
    (hc : O.le (K.mul (cN K (2 * (m + 3))) (pwR K Q (16 + 8 * m))) (cN K (m + 1))) :
    O.le (K.add (tN K Q (m + 1)) (tN K Q (m + 1))) (tN K Q m) := by
  have eE : 4 * ((m + 1 + 1) * (m + 1 + 1)) + 4 * (m + 1 + 1) + 1 = (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) + (16 + 8 * m) := by lib_nat
  have eC : cN K (4 * ((m + 1 + 1) * (m + 1 + 2))) = K.mul (cN K (4 * (m + 2))) (cN K (m + 3)) := by
    rw [← SU2CharExp.cN_mul]; congr 1; lib_nat
  have eT : cN K (4 * ((m + 1) * (m + 2))) = K.mul (cN K (4 * (m + 2))) (cN K (m + 1)) := by
    rw [← SU2CharExp.cN_mul]; congr 1; lib_nat
  have e2 : cN K (2 * (m + 3)) = K.add (cN K (m + 3)) (cN K (m + 3)) := by
    rw [show 2 * (m + 3) = (m + 3) + (m + 3) by lib_nat, cN_add]
  rw [e2] at hc
  unfold tN
  rw [eE, GKS.pwR_add, eC, eT]
  have nX := AreaLower.pw_nn K O Q hQ0 h1 (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1)
  have nA := SU2CharExp.cN_nn K O h1 (4 * (m + 2))
  have s := O.mul_le_mul_right _ _ _ hc (O.mul_nonneg _ _ nA nX)
  generalize pwR K Q (4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1) = X at s nX ⊢
  generalize pwR K Q (16 + 8 * m) = Y at s ⊢
  rw [show K.add (K.mul (K.mul (cN K (4 * (m + 2))) (cN K (m + 3))) (K.mul X Y)) (K.mul (K.mul (cN K (4 * (m + 2))) (cN K (m + 3))) (K.mul X Y))
      = K.mul (K.mul (K.add (cN K (m + 3)) (cN K (m + 3))) Y) (K.mul (cN K (4 * (m + 2))) X) by lib_ring,
    show K.mul (K.mul (cN K (4 * (m + 2))) (cN K (m + 1))) X = K.mul (cN K (m + 1)) (K.mul (cN K (4 * (m + 2))) X) by lib_ring]
  exact s

/-- **tail of the negative terms from m₀** -/
theorem tail_neg (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (m0 : Nat) (H : O.le (K.mul (cN K (2 * (m0 + 3))) (pwR K Q (16 + 8 * m0))) (cN K (m0 + 1))) :
    ∀ n j, O.le (sumF K (tN K Q) (m0 + j) n) (K.add (tN K Q (m0 + j)) (tN K Q (m0 + j)))
  | 0, j => by
    show O.le K.zero _
    have := O.add_le_add _ _ _ _ (tN_nn K O h1 Q hQ0 (m0 + j)) (tN_nn K O h1 Q hQ0 (m0 + j)); rw [K.zero_add] at this; exact this
  | n + 1, j => by
    have ih := tail_neg F h1 h10 Q hQ0 hQ1 m0 H n (j + 1)
    rw [show m0 + (j + 1) = m0 + j + 1 by lib_nat] at ih
    have r := ratio_c K O h1 Q hQ0 (m0 + j) (by
      have := cond_up K O F h1 h10 Q hQ0 hQ1 m0 H j
      rw [show m0 + j + 3 = m0 + j + 3 from rfl] at this; exact this)
    exact O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ ih r)

end GridQ

#print axioms GridQ.cancel
#print axioms GridQ.cond_up
#print axioms GridQ.ratio_c
#print axioms GridQ.tail_neg
