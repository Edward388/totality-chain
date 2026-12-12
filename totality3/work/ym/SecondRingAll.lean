/-
  ym/SecondRingAll — T45, G45 (small Q): if 8 H_{k+1} ≤ H_k for all k (H ≥ 0), then for every truncation L and
  every n, 4 C_{n+1}(L) ≤ C_n(L). Each term (j,k) of C_{n+1} with k ≥ j is matched with (j,k−1) of C_n, with
  j > k with (j−1,k) (CgShift.cg_shift); the term (0,0) vanishes. Lean 4 core only, no axioms.
-/
import ym.SecondRingA1

namespace SecondRingAll

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 SecondRingShift

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem T_zero0 (H : Nat → R) (m : Nat) : SecondRingShift.T K H (m + 1) 0 0 = K.zero := by
  unfold SecondRingShift.T; rw [Fusion.cg_top 0 0 (m + 1) (Nat.zero_lt_succ m)]; unfold cN; lib_ring

theorem tw8 (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j))
    (hr : ∀ k, O.le (K.mul (cN K 8) (H (k + 1))) (H k)) (m j k : Nat) :
    O.le (K.mul (cN K 8) (SecondRingShift.T K H (m + 1) j k))
      (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k) (sh K (fun j' => SecondRingShift.T K H m j' k) j)) := by
  have hA := sh_nn K O (fun k' => SecondRingShift.T K H m j k') (T_nn K O h1 H hH m j) k
  have hB := sh_nn K O (fun j' => SecondRingShift.T K H m j' k) (fun j' => T_nn K O h1 H hH m j' k) j
  have hR : O.le K.zero (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k) (sh K (fun j' => SecondRingShift.T K H m j' k) j)) := by
    have := O.add_le_add _ _ _ _ hA hB
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have z0 : K.mul (cN K 8) (SecondRingShift.T K H (m + 1) 0 0) = K.zero := by rw [T_zero0]; lib_ring
  cases Nat.le_total j k with
  | inl hjk =>
    cases k with
    | zero =>
      have e : j = 0 := Nat.le_antisymm hjk (Nat.zero_le _)
      subst e; rw [z0]; exact hR
    | succ k =>
      have hc : Fusion.cg j (k + 1) (m + 1) = Fusion.cg j k m := CgShift.cg_shift j k m hjk
      have step : O.le (K.mul (cN K 8) (SecondRingShift.T K H (m + 1) j (k + 1))) (SecondRingShift.T K H m j k) := by
        unfold SecondRingShift.T; rw [hc]
        have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg j k m)
        have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg j k m)) (H j)) (hr k) (O.mul_nonneg _ _ nc (hH j))
        rw [show K.mul (K.mul (cN K 8) (H (k + 1))) (K.mul (cN K (Fusion.cg j k m)) (H j))
            = K.mul (cN K 8) (K.mul (cN K (Fusion.cg j k m)) (K.mul (H j) (H (k + 1)))) by lib_ring,
          show K.mul (H k) (K.mul (cN K (Fusion.cg j k m)) (H j))
            = K.mul (cN K (Fusion.cg j k m)) (K.mul (H j) (H k)) by lib_ring] at this
        exact this
      refine O.le_trans _ _ _ step ?_
      have := O.add_le_add _ _ _ _ (O.le_refl (sh K (fun k' => SecondRingShift.T K H m j k') (k + 1))) hB
      rw [show K.add (sh K (fun k' => SecondRingShift.T K H m j k') (k + 1)) K.zero = SecondRingShift.T K H m j k by
        show K.add (SecondRingShift.T K H m j k) K.zero = _; lib_ring] at this
      exact this
  | inr hkj =>
    cases j with
    | zero =>
      have e : k = 0 := Nat.le_antisymm hkj (Nat.zero_le _)
      subst e; rw [z0]; exact hR
    | succ j =>
      have hc : Fusion.cg (j + 1) k (m + 1) = Fusion.cg j k m := by
        rw [L1Full.cg_comm, CgShift.cg_shift k j m hkj, L1Full.cg_comm]
      have step : O.le (K.mul (cN K 8) (SecondRingShift.T K H (m + 1) (j + 1) k)) (SecondRingShift.T K H m j k) := by
        unfold SecondRingShift.T; rw [hc]
        have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg j k m)
        have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg j k m)) (H k)) (hr j) (O.mul_nonneg _ _ nc (hH k))
        rw [show K.mul (K.mul (cN K 8) (H (j + 1))) (K.mul (cN K (Fusion.cg j k m)) (H k))
            = K.mul (cN K 8) (K.mul (cN K (Fusion.cg j k m)) (K.mul (H (j + 1)) (H k))) by lib_ring,
          show K.mul (H j) (K.mul (cN K (Fusion.cg j k m)) (H k))
            = K.mul (cN K (Fusion.cg j k m)) (K.mul (H j) (H k)) by lib_ring] at this
        exact this
      refine O.le_trans _ _ _ step ?_
      have := O.add_le_add _ _ _ _ hA (O.le_refl (sh K (fun j' => SecondRingShift.T K H m j' k) (j + 1)))
      rw [show K.add K.zero (sh K (fun j' => SecondRingShift.T K H m j' k) (j + 1)) = SecondRingShift.T K H m j k by
        show K.add K.zero (SecondRingShift.T K H m j k) = _; lib_ring] at this
      exact this

/-- **4 C_{m+1} ≤ C_m for every m and every truncation**, when 8 H_{k+1} ≤ H_k -/
theorem shift_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j))
    (hr : ∀ k, O.le (K.mul (cN K 8) (H (k + 1))) (H k)) (m L : Nat) :
    O.le (K.mul (cN K 4) (C K H L (m + 1))) (C K H L m) := by
  rw [SecondRingShift.C_eq, SecondRingShift.C_eq]
  have s1 := sumN_mono K O _ _ (fun j => sumN_mono K O _ _ (fun k => tw8 K O h1 H hH hr m j k) L) L
  have e1 : K.mul (cN K 8) (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H (m + 1) j k) L) L)
      = sumN K (fun j => sumN K (fun k => K.mul (cN K 8) (SecondRingShift.T K H (m + 1) j k)) L) L := by
    rw [← sumN_mul]; exact SecondRing.sumN_ext_lt K _ _ L (fun j _ => by rw [← sumN_mul])
  rw [← e1] at s1
  have eS : sumN K (fun j => sumN K (fun k => K.add (sh K (fun k' => SecondRingShift.T K H m j k') k) (sh K (fun j' => SecondRingShift.T K H m j' k) j)) L) L
      = K.add (sumN K (fun j => sumN K (sh K (fun k' => SecondRingShift.T K H m j k')) L) L)
          (sumN K (sh K (fun j' => sumN K (fun k => SecondRingShift.T K H m j' k) L)) L) := by
    rw [← sumN_add]
    apply SecondRing.sumN_ext_lt K _ _ L
    intro j _
    cases j with
    | zero =>
      show sumN K (fun k => K.add (sh K (fun k' => SecondRingShift.T K H m 0 k') k) K.zero) L
        = K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L) K.zero
      rw [show K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L) K.zero = sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L by lib_ring]
      apply SecondRing.sumN_ext_lt K _ _ L; intro k _; lib_ring
    | succ j =>
      show _ = K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m (j + 1) k')) L) (sumN K (fun k => SecondRingShift.T K H m j k) L)
      rw [← sumN_add]; rfl
  rw [eS] at s1
  have s2 := O.add_le_add _ _ _ _
    (sumN_mono K O _ _ (fun j => sh_sum_le K O _ (T_nn K O h1 H hH m j) L) L)
    (sh_sum_le K O _ (fun j => sumN_nn K O _ (T_nn K O h1 H hH m j) L) L)
  have s := O.le_trans _ _ _ s1 s2
  generalize sumN K (fun j => sumN K (fun k => SecondRingShift.T K H (m + 1) j k) L) L = X at s ⊢
  generalize sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L = Y at s ⊢
  rw [show K.mul (cN K 8) X = K.mul (K.mul (cN K 4) X) (cN K 2) by unfold cN; lib_ring,
    show K.add Y Y = K.mul Y (cN K 2) by unfold cN; lib_ring] at s
  exact O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 2) (GridQ.cN_pos K O h1 h10 1) s

end SecondRingAll

#print axioms SecondRingAll.T_zero0
#print axioms SecondRingAll.tw8
#print axioms SecondRingAll.shift_all
