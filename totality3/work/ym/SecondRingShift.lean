/-
  ym/SecondRingShift — T45, G45a1: for a nonnegative list H with H_{k+2} ≤ ρ H_{k+1} (k ≥ 0), the
  bond-moving coefficients C_n(L) = Σ_{j<L} Σ_{k<L} cg(j,k,n) H_j H_k satisfy, for every truncation L and n ≥ 2,
    C_{n+1}(L) ≤ 2ρ C_n(L).
  Each term (j,k) of C_{n+1} with k ≥ j is matched with (j,k−1) of C_n, and with j > k with (j−1,k)
  (CgShift.cg_shift); the larger index is ≥ 2 because j + k ≥ n + 1 ≥ 3. Lean 4 core only, no axioms.
-/
import ym.SecondRingC1
import ym.CgShift
import ym.L1Full

namespace SecondRingShift

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T (H : Nat → R) (n j k : Nat) : R := K.mul (cN K (Fusion.cg j k n)) (K.mul (H j) (H k))

def sh (f : Nat → R) : Nat → R
  | 0 => K.zero
  | k + 1 => f k

theorem T_nn (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (n j k : Nat) :
    O.le K.zero (T K H n j k) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (hH j) (hH k))

theorem sh_nn (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) : ∀ k, O.le K.zero (sh K f k)
  | 0 => O.le_refl _
  | k + 1 => hf k

theorem sh_sum_le (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) : ∀ L, O.le (sumN K (sh K f) L) (sumN K f L)
  | 0 => O.le_refl _
  | L + 1 => by
    rw [sumN_shift]
    show O.le (K.add K.zero (sumN K f L)) (sumN K f (L + 1))
    rw [show K.add K.zero (sumN K f L) = sumN K f L by lib_ring]
    exact sumN_succ_ge K O f hf L

theorem sumN_zero : ∀ L, sumN K (fun _ => K.zero) L = K.zero
  | 0 => rfl
  | L + 1 => by show K.add (sumN K (fun _ => K.zero) L) K.zero = K.zero; rw [sumN_zero L]; lib_ring

theorem cg_zero_small (j k m : Nat) (hj : j ≤ 1) (hk : k ≤ 1) : Fusion.cg j k (m + 3) = 0 :=
  Fusion.cg_top j k (m + 3) (Nat.lt_of_le_of_lt (Nat.add_le_add hj hk) (Nat.le_add_left 3 m))

theorem T_zero_small (H : Nat → R) (j k m : Nat) (hj : j ≤ 1) (hk : k ≤ 1) : T K H (m + 3) j k = K.zero := by
  unfold T; rw [cg_zero_small j k m hj hk]; unfold cN; lib_ring

/-- termwise matching -/
theorem tw (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρ : R) (hρ : O.le K.zero ρ)
    (hr : ∀ k, O.le (H (k + 2)) (K.mul ρ (H (k + 1)))) (m j k : Nat) :
    O.le (T K H (m + 3) j k)
      (K.mul ρ (K.add (sh K (fun k' => T K H (m + 2) j k') k) (sh K (fun j' => T K H (m + 2) j' k) j))) := by
  have hA := sh_nn K O (fun k' => T K H (m + 2) j k') (T_nn K O h1 H hH (m + 2) j) k
  have hB := sh_nn K O (fun j' => T K H (m + 2) j' k) (fun j' => T_nn K O h1 H hH (m + 2) j' k) j
  have hR : O.le K.zero (K.mul ρ (K.add (sh K (fun k' => T K H (m + 2) j k') k) (sh K (fun j' => T K H (m + 2) j' k) j))) := by
    have := O.add_le_add _ _ _ _ hA hB
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact O.mul_nonneg _ _ hρ this
  cases Nat.le_total j k with
  | inl hjk =>
    cases k with
    | zero => rw [T_zero_small K H j 0 m (Nat.le_trans hjk (Nat.zero_le 1)) (Nat.zero_le 1)]; exact hR
    | succ k =>
      cases k with
      | zero => rw [T_zero_small K H j 1 m hjk (Nat.le_refl 1)]; exact hR
      | succ k =>
        -- term (j, k+2) ↦ (j, k+1)
        have hc : Fusion.cg j (k + 2) (m + 3) = Fusion.cg j (k + 1) (m + 2) :=
          CgShift.cg_shift j (k + 1) (m + 2) hjk
        have step : O.le (T K H (m + 3) j (k + 2)) (K.mul ρ (T K H (m + 2) j (k + 1))) := by
          unfold T
          rw [hc]
          have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg j (k + 1) (m + 2))
          have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg j (k + 1) (m + 2))) (H j)) (hr k)
            (O.mul_nonneg _ _ nc (hH j))
          rw [show K.mul (H (k + 2)) (K.mul (cN K (Fusion.cg j (k + 1) (m + 2))) (H j))
              = K.mul (cN K (Fusion.cg j (k + 1) (m + 2))) (K.mul (H j) (H (k + 2))) by lib_ring,
            show K.mul (K.mul ρ (H (k + 1))) (K.mul (cN K (Fusion.cg j (k + 1) (m + 2))) (H j))
              = K.mul ρ (K.mul (cN K (Fusion.cg j (k + 1) (m + 2))) (K.mul (H j) (H (k + 1)))) by lib_ring] at this
          exact this
        refine O.le_trans _ _ _ step ?_
        have := O.mul_le_mul_right _ _ ρ (O.add_le_add _ _ _ _ (O.le_refl (sh K (fun k' => T K H (m + 2) j k') (k + 2))) hB) hρ
        rw [show K.add (sh K (fun k' => T K H (m + 2) j k') (k + 2)) K.zero = T K H (m + 2) j (k + 1) by
          show K.add (T K H (m + 2) j (k + 1)) K.zero = _; lib_ring] at this
        rw [K.mul_comm ρ (T K H (m + 2) j (k + 1)), K.mul_comm ρ]; exact this
  | inr hkj =>
    cases j with
    | zero => rw [T_zero_small K H 0 k m (Nat.zero_le 1) (Nat.le_trans hkj (Nat.zero_le 1))]; exact hR
    | succ j =>
      cases j with
      | zero => rw [T_zero_small K H 1 k m (Nat.le_refl 1) hkj]; exact hR
      | succ j =>
        have hc : Fusion.cg (j + 2) k (m + 3) = Fusion.cg (j + 1) k (m + 2) := by
          rw [L1Full.cg_comm, CgShift.cg_shift k (j + 1) (m + 2) hkj, L1Full.cg_comm]
        have step : O.le (T K H (m + 3) (j + 2) k) (K.mul ρ (T K H (m + 2) (j + 1) k)) := by
          unfold T
          rw [hc]
          have nc := SU2CharExp.cN_nn K O h1 (Fusion.cg (j + 1) k (m + 2))
          have := O.mul_le_mul_right _ _ (K.mul (cN K (Fusion.cg (j + 1) k (m + 2))) (H k)) (hr j)
            (O.mul_nonneg _ _ nc (hH k))
          rw [show K.mul (H (j + 2)) (K.mul (cN K (Fusion.cg (j + 1) k (m + 2))) (H k))
              = K.mul (cN K (Fusion.cg (j + 1) k (m + 2))) (K.mul (H (j + 2)) (H k)) by lib_ring,
            show K.mul (K.mul ρ (H (j + 1))) (K.mul (cN K (Fusion.cg (j + 1) k (m + 2))) (H k))
              = K.mul ρ (K.mul (cN K (Fusion.cg (j + 1) k (m + 2))) (K.mul (H (j + 1)) (H k))) by lib_ring] at this
          exact this
        refine O.le_trans _ _ _ step ?_
        have := O.mul_le_mul_right _ _ ρ (O.add_le_add _ _ _ _ hA (O.le_refl (sh K (fun j' => T K H (m + 2) j' k) (j + 2)))) hρ
        rw [show K.add K.zero (sh K (fun j' => T K H (m + 2) j' k) (j + 2)) = T K H (m + 2) (j + 1) k by
          show K.add K.zero (T K H (m + 2) (j + 1) k) = _; lib_ring] at this
        rw [K.mul_comm ρ (T K H (m + 2) (j + 1) k), K.mul_comm ρ]; exact this

theorem C_eq (H : Nat → R) (L n : Nat) : C K H L n = sumN K (fun j => sumN K (fun k => T K H n j k) L) L := rfl

/-- **C_{n+1} ≤ 2ρ C_n for n ≥ 2, every truncation** -/
theorem shift_bound (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (ρ : R) (hρ : O.le K.zero ρ)
    (hr : ∀ k, O.le (H (k + 2)) (K.mul ρ (H (k + 1)))) (m L : Nat) :
    O.le (C K H L (m + 3)) (K.mul (K.add ρ ρ) (C K H L (m + 2))) := by
  rw [C_eq, C_eq]
  have s1 := sumN_mono K O _ _ (fun j => sumN_mono K O _ _ (fun k => tw K O h1 H hH ρ hρ hr m j k) L) L
  refine O.le_trans _ _ _ s1 ?_
  -- split the double sum of ρ(A + B)
  have eS : sumN K (fun j => sumN K (fun k => K.mul ρ (K.add (sh K (fun k' => T K H (m + 2) j k') k)
      (sh K (fun j' => T K H (m + 2) j' k) j))) L) L
      = K.mul ρ (K.add (sumN K (fun j => sumN K (sh K (fun k' => T K H (m + 2) j k')) L) L)
          (sumN K (sh K (fun j' => sumN K (fun k => T K H (m + 2) j' k) L)) L)) := by
    rw [← sumN_add, ← sumN_mul]
    apply SecondRing.sumN_ext_lt K _ _ L
    intro j _
    cases j with
    | zero =>
      show sumN K (fun k => K.mul ρ (K.add (sh K (fun k' => T K H (m + 2) 0 k') k) K.zero)) L
        = K.mul ρ (K.add (sumN K (sh K (fun k' => T K H (m + 2) 0 k')) L) K.zero)
      rw [show K.add (sumN K (sh K (fun k' => T K H (m + 2) 0 k')) L) K.zero = sumN K (sh K (fun k' => T K H (m + 2) 0 k')) L by lib_ring,
        ← sumN_mul]
      apply SecondRing.sumN_ext_lt K _ _ L; intro k _; lib_ring
    | succ j =>
      show _ = K.mul ρ (K.add (sumN K (sh K (fun k' => T K H (m + 2) (j + 1) k')) L) (sumN K (fun k => T K H (m + 2) j k) L))
      rw [← sumN_add, ← sumN_mul]; rfl
  rw [eS, show K.mul (K.add ρ ρ) (sumN K (fun j => sumN K (fun k => T K H (m + 2) j k) L) L)
      = K.mul ρ (K.add (sumN K (fun j => sumN K (fun k => T K H (m + 2) j k) L) L)
          (sumN K (fun j => sumN K (fun k => T K H (m + 2) j k) L) L)) by lib_ring]
  rw [K.mul_comm ρ, K.mul_comm ρ]
  apply O.mul_le_mul_right _ _ _ _ hρ
  apply O.add_le_add
  · exact sumN_mono K O _ _ (fun j => sh_sum_le K O _ (T_nn K O h1 H hH (m + 2) j) L) L
  · exact sh_sum_le K O _ (fun j => sumN_nn K O _ (T_nn K O h1 H hH (m + 2) j) L) L

end SecondRingShift

#print axioms SecondRingShift.T_nn
#print axioms SecondRingShift.sh_nn
#print axioms SecondRingShift.sh_sum_le
#print axioms SecondRingShift.sumN_zero
#print axioms SecondRingShift.cg_zero_small
#print axioms SecondRingShift.T_zero_small
#print axioms SecondRingShift.tw
#print axioms SecondRingShift.shift_bound
