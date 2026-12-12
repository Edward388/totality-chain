/-
  ym/RatioClass — T45, G57 (uniform ratio class under bond moving): if H ≥ 0 and H_{k+1} ≤ σH_k for all k, then
  for every truncation L and every m, C_{m+1}(L) ≤ 2σ C_m(L) (each pair of C_{m+1} raises from a pair of C_m by its
  larger index; the pair (0,0) does not occur at m+1 ≥ 1). Lean 4 core only, no axioms.
-/
import ym.SecondRingAll

namespace RatioClass

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 SecondRingShift

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tw_s (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρ : R) (hρ : O.le K.zero ρ)
    (hr : ∀ k, O.le (H (k + 1)) (K.mul ρ (H k))) (m j k : Nat) :
    O.le (SecondRingShift.T K H (m + 1) j k) (K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k) (sh K (fun j' => SecondRingShift.T K H m j' k) j))) := by
  have hA := sh_nn K O (fun k' => SecondRingShift.T K H m j k') (T_nn K O h1 H hH m j) k
  have hB := sh_nn K O (fun j' => SecondRingShift.T K H m j' k) (fun j' => T_nn K O h1 H hH m j' k) j
  have hR : O.le K.zero (K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k) (sh K (fun j' => SecondRingShift.T K H m j' k) j))) := by
    have := O.add_le_add _ _ _ _ hA hB
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact O.mul_nonneg _ _ hρ this
  have z0 : SecondRingShift.T K H (m + 1) 0 0 = K.zero := SecondRingAll.T_zero0 K H m
  cases Nat.le_total j k with
  | inl hjk =>
    cases k with
    | zero =>
      have e : j = 0 := Nat.le_antisymm hjk (Nat.zero_le _)
      subst e; rw [z0]; exact hR
    | succ k =>
      have hc : Fusion.cg j (k + 1) (m + 1) = Fusion.cg j k m := CgShift.cg_shift j k m hjk
      have step : O.le (SecondRingShift.T K H (m + 1) j (k + 1)) (K.mul ρ (SecondRingShift.T K H m j k)) := by
        unfold SecondRingShift.T; rw [hc]
        have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg j k m)
        have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg j k m)) (H j)) (hr k) (O.mul_nonneg _ _ nc (hH j))
        rw [show K.mul (H (k + 1)) (K.mul (cN K (Fusion.cg j k m)) (H j))
            = K.mul (cN K (Fusion.cg j k m)) (K.mul (H j) (H (k + 1))) by lib_ring,
          show K.mul (K.mul ρ (H k)) (K.mul (cN K (Fusion.cg j k m)) (H j))
            = K.mul ρ (K.mul (cN K (Fusion.cg j k m)) (K.mul (H j) (H k))) by lib_ring] at this
        exact this
      refine O.le_trans _ _ _ step ?_
      have := O.mul_le_mul_right _ _ ρ (O.add_le_add _ _ _ _ (O.le_refl (sh K (fun k' => SecondRingShift.T K H m j k') (k + 1))) hB) hρ
      rw [show K.add (sh K (fun k' => SecondRingShift.T K H m j k') (k + 1)) K.zero = SecondRingShift.T K H m j k by
        show K.add (SecondRingShift.T K H m j k) K.zero = _; lib_ring] at this
      rw [K.mul_comm ρ (SecondRingShift.T K H m j k), K.mul_comm ρ]; exact this
  | inr hkj =>
    cases j with
    | zero =>
      have e : k = 0 := Nat.le_antisymm hkj (Nat.zero_le _)
      subst e; rw [z0]; exact hR
    | succ j =>
      have hc : Fusion.cg (j + 1) k (m + 1) = Fusion.cg j k m := by
        rw [L1Full.cg_comm, CgShift.cg_shift k j m hkj, L1Full.cg_comm]
      have step : O.le (SecondRingShift.T K H (m + 1) (j + 1) k) (K.mul ρ (SecondRingShift.T K H m j k)) := by
        unfold SecondRingShift.T; rw [hc]
        have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg j k m)
        have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg j k m)) (H k)) (hr j) (O.mul_nonneg _ _ nc (hH k))
        rw [show K.mul (H (j + 1)) (K.mul (cN K (Fusion.cg j k m)) (H k))
            = K.mul (cN K (Fusion.cg j k m)) (K.mul (H (j + 1)) (H k)) by lib_ring,
          show K.mul (K.mul ρ (H j)) (K.mul (cN K (Fusion.cg j k m)) (H k))
            = K.mul ρ (K.mul (cN K (Fusion.cg j k m)) (K.mul (H j) (H k))) by lib_ring] at this
        exact this
      refine O.le_trans _ _ _ step ?_
      have := O.mul_le_mul_right _ _ ρ (O.add_le_add _ _ _ _ hA (O.le_refl (sh K (fun j' => SecondRingShift.T K H m j' k) (j + 1)))) hρ
      rw [show K.add K.zero (sh K (fun j' => SecondRingShift.T K H m j' k) (j + 1)) = SecondRingShift.T K H m j k by
        show K.add K.zero (SecondRingShift.T K H m j k) = _; lib_ring] at this
      rw [K.mul_comm ρ (SecondRingShift.T K H m j k), K.mul_comm ρ]; exact this

theorem shift_sigma (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρ : R) (hρ : O.le K.zero ρ)
    (hr : ∀ k, O.le (H (k + 1)) (K.mul ρ (H k))) (m L : Nat) :
    O.le (C K H L (m + 1)) (K.mul (K.add ρ ρ) (C K H L m)) := by
  rw [SecondRingShift.C_eq, SecondRingShift.C_eq]
  have s1 := sumN_mono K O _ _ (fun j => sumN_mono K O _ _ (fun k => tw_s K O h1 H hH ρ hρ hr m j k) L) L
  refine O.le_trans _ _ _ s1 ?_
  -- split the double sum of ρ(A + B)
  have eS : sumN K (fun j => sumN K (fun k => K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m j k') k)
      (sh K (fun j' => SecondRingShift.T K H m j' k) j))) L) L
      = K.mul ρ (K.add (sumN K (fun j => sumN K (sh K (fun k' => SecondRingShift.T K H m j k')) L) L)
          (sumN K (sh K (fun j' => sumN K (fun k => SecondRingShift.T K H m j' k) L)) L)) := by
    rw [← sumN_add, ← sumN_mul]
    apply SecondRing.sumN_ext_lt K _ _ L
    intro j _
    cases j with
    | zero =>
      show sumN K (fun k => K.mul ρ (K.add (sh K (fun k' => SecondRingShift.T K H m 0 k') k) K.zero)) L
        = K.mul ρ (K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L) K.zero)
      rw [show K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L) K.zero = sumN K (sh K (fun k' => SecondRingShift.T K H m 0 k')) L by lib_ring,
        ← sumN_mul]
      apply SecondRing.sumN_ext_lt K _ _ L; intro k _; lib_ring
    | succ j =>
      show _ = K.mul ρ (K.add (sumN K (sh K (fun k' => SecondRingShift.T K H m (j + 1) k')) L) (sumN K (fun k => SecondRingShift.T K H m j k) L))
      rw [← sumN_add, ← sumN_mul]; rfl
  rw [eS, show K.mul (K.add ρ ρ) (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L)
      = K.mul ρ (K.add (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L)
          (sumN K (fun j => sumN K (fun k => SecondRingShift.T K H m j k) L) L)) by lib_ring]
  rw [K.mul_comm ρ, K.mul_comm ρ]
  apply O.mul_le_mul_right _ _ _ _ hρ
  apply O.add_le_add
  · exact sumN_mono K O _ _ (fun j => sh_sum_le K O _ (T_nn K O h1 H hH m j) L) L
  · exact sh_sum_le K O _ (fun j => sumN_nn K O _ (T_nn K O h1 H hH m j) L) L

end RatioClass

#print axioms RatioClass.tw_s
#print axioms RatioClass.shift_sigma
