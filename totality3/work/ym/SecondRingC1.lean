/-
  ym/SecondRingC1 — T45, G45 (small Q): the first two bond-moving coefficients of a nonnegative list H,
    C_n(L) = Σ_{j<L} Σ_{k<L} cg(j,k,n) H_j H_k,
  satisfy 32 C₁(L) ≤ 9 C₀(L) for every truncation L as soon as 64 H_{j+1} ≤ 9 H_j for all j
  (for the heat list H_j = (j+1) Q^{2j(j+2)} this is 64(j+2) Q^{4j+6} ≤ 9(j+1), i.e. Q ≤ 0.64 at j = 0).
  Lean 4 core only, no axioms.
-/
import ym.SecondRing
import ym.CgSplit
import ym.SmallQ
import ym.GridQ

namespace SecondRingC1

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def C (H : Nat → R) (L n : Nat) : R :=
  sumN K (fun j => sumN K (fun k => K.mul (cN K (Fusion.cg j k n)) (K.mul (H j) (H k))) L) L

theorem dsum_zero (f : Nat → R) (t : Nat) : ∀ L, L ≤ t →
    sumN K (fun k => K.mul (cN K (SU2Haar.dl k t)) (f k)) L = K.zero
  | 0, _ => rfl
  | L + 1, h => by
    show K.add (sumN K (fun k => K.mul (cN K (SU2Haar.dl k t)) (f k)) L) (K.mul (cN K (SU2Haar.dl L t)) (f L)) = K.zero
    rw [dsum_zero f t L (Nat.le_of_succ_le h), SU2Char.dl_lt L t h]; unfold cN; lib_ring

theorem dsum_eq (f : Nat → R) (t : Nat) : ∀ L, t < L →
    sumN K (fun k => K.mul (cN K (SU2Haar.dl k t)) (f k)) L = f t
  | 0, h => absurd h (Nat.not_lt_zero _)
  | L + 1, h => by
    show K.add (sumN K (fun k => K.mul (cN K (SU2Haar.dl k t)) (f k)) L) (K.mul (cN K (SU2Haar.dl L t)) (f L)) = f t
    cases Nat.lt_or_ge t L with
    | inl h' => rw [dsum_eq f t L h', SU2Char.dl_gt L t h']; unfold cN; lib_ring
    | inr h' =>
      have e : t = L := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      subst e
      rw [dsum_zero K f t t (Nat.le_refl _), SU2Char.dl_self]; unfold cN; lib_ring

theorem dsum_le (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) (t L : Nat) :
    O.le (sumN K (fun k => K.mul (cN K (SU2Haar.dl k t)) (f k)) L) (f t) := by
  cases Nat.lt_or_ge t L with
  | inl h => rw [dsum_eq K f t L h]; exact O.le_refl _
  | inr h => rw [dsum_zero K f t L h]; exact hf t

theorem sumN_mono (f g : Nat → R) (h : ∀ j, O.le (f j) (g j)) : ∀ n, O.le (sumN K f n) (sumN K g n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (sumN_mono f g h n) (h n)

theorem sumN_nn (f : Nat → R) (h : ∀ j, O.le K.zero (f j)) : ∀ n, O.le K.zero (sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => by
    have := O.add_le_add _ _ _ _ (sumN_nn f h n) (h n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

theorem sumN_succ_ge (f : Nat → R) (h : ∀ j, O.le K.zero (f j)) (n : Nat) :
    O.le (sumN K f n) (sumN K f (n + 1)) := by
  have := O.add_le_add _ _ _ _ (O.le_refl (sumN K f n)) (h n)
  rw [show K.add (sumN K f n) K.zero = sumN K f n by lib_ring] at this; exact this

theorem c0_eq (H : Nat → R) (L : Nat) : C K H L 0 = sumN K (fun j => K.mul (H j) (H j)) L := by
  unfold C
  apply SecondRing.sumN_ext_lt K _ _ L
  intro j hj
  rw [SecondRing.sumN_ext_lt K _ (fun k => K.mul (H j) (K.mul (cN K (SU2Haar.dl k j)) (H k))) L (fun k _ => by
    rw [CgSplit.cg_zero, SU2Haar.dl_symm]; lib_ring), sumN_mul, dsum_eq K H j L hj]

theorem c1_le (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (L : Nat) :
    O.le (C K H L 1) (K.add (sumN K (fun j => K.mul (H j) (H (j + 1))) L) (sumN K (fun j => K.mul (H j) (H (j + 1))) L)) := by
  have eC : C K H L 1 = K.add
      (sumN K (fun j => K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl k (j + 1))) (H k)) L)) L)
      (sumN K (fun j => K.mul (H j) (sumN K (fun k => K.mul (cN K (SU2Haar.dl (k + 1) j)) (H k)) L)) L) := by
    unfold C
    rw [← sumN_add]
    apply SecondRing.sumN_ext_lt K _ _ L
    intro j _
    rw [← sumN_mul, ← sumN_mul, ← sumN_add]
    apply SecondRing.sumN_ext_lt K _ _ L
    intro k _
    rw [CgSplit.cg_one, cN_add]; lib_ring
  rw [eC]
  apply O.add_le_add
  · apply sumN_mono K O
    intro j
    have := O.mul_le_mul_right _ _ (H j) (dsum_le K O H hH (j + 1) L) (hH j)
    rw [K.mul_comm _ (H j), K.mul_comm (H (j + 1)) (H j)] at this; exact this
  · cases L with
    | zero => exact O.le_refl _
    | succ L =>
      rw [sumN_shift]
      have hb : ∀ j, O.le (K.mul (H (j + 1)) (sumN K (fun k => K.mul (cN K (SU2Haar.dl (k + 1) (j + 1))) (H k)) (L + 1)))
          (K.mul (H j) (H (j + 1))) := by
        intro j
        have := O.mul_le_mul_right _ _ (H (j + 1)) (dsum_le K O H hH j (L + 1)) (hH (j + 1))
        rw [K.mul_comm _ (H (j + 1))] at this; exact this
      have h0 : K.mul (H 0) (sumN K (fun k => K.mul (cN K (SU2Haar.dl (k + 1) 0)) (H k)) (L + 1)) = K.zero := by
        rw [SecondRing.sumN_ext_lt K (fun k => K.mul (cN K (SU2Haar.dl (k + 1) 0)) (H k)) (fun k => K.mul K.zero (H k)) (L + 1)
          (fun k _ => by show K.mul (cN K 0) (H k) = _; rfl), sumN_mul]; lib_ring
      rw [h0]
      have hm := sumN_mono K O _ _ hb L
      have hg := sumN_succ_ge K O (fun j => K.mul (H j) (H (j + 1))) (fun j => O.mul_nonneg _ _ (hH j) (hH (j + 1))) L
      have := O.le_trans _ _ _ hm hg
      rw [show ∀ x : R, K.add K.zero x = x from fun x => by lib_ring]; exact this

/-- **32 C₁ ≤ 9 C₀** for every truncation, when 64 H_{j+1} ≤ 9 H_j -/
theorem c1_c0 (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j))
    (hr : ∀ j, O.le (K.mul (cN K 64) (H (j + 1))) (K.mul (cN K 9) (H j))) (L : Nat) :
    O.le (K.mul (cN K 32) (C K H L 1)) (K.mul (cN K 9) (C K H L 0)) := by
  have h32 := O.mul_le_mul_right _ _ (cN K 32) (c1_le K O h1 H hH L) (SU2CharExp.cN_nn K O h1 32)
  have ht : ∀ j, O.le (K.mul (cN K 64) (K.mul (H j) (H (j + 1)))) (K.mul (cN K 9) (K.mul (H j) (H j))) := by
    intro j
    have := O.mul_le_mul_right _ _ (H j) (hr j) (hH j)
    rw [show K.mul (K.mul (cN K 64) (H (j + 1))) (H j) = K.mul (cN K 64) (K.mul (H j) (H (j + 1))) by lib_ring,
      show K.mul (K.mul (cN K 9) (H j)) (H j) = K.mul (cN K 9) (K.mul (H j) (H j)) by lib_ring] at this
    exact this
  have hs := sumN_mono K O _ _ ht L
  rw [sumN_mul, sumN_mul, ← c0_eq K H L] at hs
  rw [K.mul_comm (cN K 32)]
  refine O.le_trans _ _ _ h32 ?_
  rw [show K.mul (K.add (sumN K (fun j => K.mul (H j) (H (j + 1))) L) (sumN K (fun j => K.mul (H j) (H (j + 1))) L)) (cN K 32)
      = K.mul (cN K 64) (sumN K (fun j => K.mul (H j) (H (j + 1))) L) by unfold cN; lib_ring]
  exact hs

/-- heat list in the form of `SecondRing.eH`: H_j = (j+1) Q^{2j(j+2)} -/
def hH (Q : R) (j : Nat) : R := K.mul (cN K (j + 1)) (pwR K Q (j * (j + 2) + j * (j + 2)))

theorem hH_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (j : Nat) : O.le K.zero (hH K Q j) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)

/-- **heat ratio**: 0 ≤ Q ≤ 1 and 128 Q⁶ ≤ 9 give 64 H_{j+1} ≤ 9 H_j -/
theorem hH_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h128 : O.le (K.mul (cN K 128) (pwR K Q 6)) (cN K 9)) (j : Nat) :
    O.le (K.mul (cN K 64) (hH K Q (j + 1))) (K.mul (cN K 9) (hH K Q j)) := by
  unfold hH
  have eE : (j + 1) * (j + 1 + 2) + (j + 1) * (j + 1 + 2) = (j * (j + 2) + j * (j + 2)) + (6 + 4 * j) := by lib_nat
  rw [eE, GKS.pwR_add, show j + 1 + 1 = j + 2 from rfl]
  generalize hP : pwR K Q (j * (j + 2) + j * (j + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have hr := SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 (4 * j)
  have hs0 := AreaLower.pw_nn K O Q hQ0 h1 6
  have nj2 := SU2CharExp.cN_nn K O h1 (j + 2)
  have nj1 := SU2CharExp.cN_nn K O h1 (j + 1)
  -- step 1: replace Q^{6+4j} by Q⁶
  have hcp : O.le K.zero (K.mul (cN K 64) (K.mul (cN K (j + 2)) P)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 64) (O.mul_nonneg _ _ nj2 hP0)
  have s1 := O.mul_le_mul_right _ _ _ hr hcp
  -- step 2: 2·(64 (j+2) P Q⁶) ≤ 9 (j+2) P
  have s2 := O.mul_le_mul_right _ _ (K.mul (cN K (j + 2)) P) h128 (O.mul_nonneg _ _ nj2 hP0)
  -- step 3: (j+2) ≤ 2(j+1)
  have m := SU2CharExp.cN_mono K O h1 (j + 2) (2 * (j + 1)) (by
    show j + 2 ≤ 2 * (j + 1)
    rw [show 2 * (j + 1) = (j + 2) + j by lib_nat]; exact Nat.le_add_right _ _)
  rw [SU2CharExp.cN_mul] at m
  have s3 := O.mul_le_mul_right _ _ (K.mul (cN K 9) P) m (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 9) hP0)
  have s23 := O.le_trans _ _ _ s2 (by
    rw [show K.mul (cN K 9) (K.mul (cN K (j + 2)) P) = K.mul (cN K (j + 2)) (K.mul (cN K 9) P) by lib_ring]; exact s3)
  have s12 := O.mul_le_mul_right _ _ (cN K 2) s1 (SU2CharExp.cN_nn K O h1 2)
  have fin := O.le_trans _ _ _ s12 (by
    rw [show K.mul (K.mul (pwR K Q 6) (K.mul (cN K 64) (K.mul (cN K (j + 2)) P))) (cN K 2)
        = K.mul (K.mul (cN K 128) (pwR K Q 6)) (K.mul (cN K (j + 2)) P) by unfold cN; lib_ring]; exact s23)
  rw [show K.mul (K.mul (pwR K Q (6 + 4 * j)) (K.mul (cN K 64) (K.mul (cN K (j + 2)) P))) (cN K 2)
      = K.mul (K.mul (cN K 64) (K.mul (cN K (j + 2)) (K.mul P (pwR K Q (6 + 4 * j))))) (cN K 2) by lib_ring,
    show K.mul (K.mul (cN K 2) (cN K (j + 1))) (K.mul (cN K 9) P)
      = K.mul (K.mul (cN K 9) (K.mul (cN K (j + 1)) P)) (cN K 2) by lib_ring] at fin
  exact O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 2) (GridQ.cN_pos K O h1 h10 1) fin

/-- **heat list, every truncation**: 0 ≤ Q ≤ 1, 128 Q⁶ ≤ 9 ⇒ 32 C₁(L) ≤ 9 C₀(L) -/
theorem heat_c1_c0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h128 : O.le (K.mul (cN K 128) (pwR K Q 6)) (cN K 9)) (L : Nat) :
    O.le (K.mul (cN K 32) (C K (hH K Q) L 1)) (K.mul (cN K 9) (C K (hH K Q) L 0)) :=
  c1_c0 K O h1 (hH K Q) (hH_nn K O h1 Q hQ0) (hH_ratio K O h1 h10 Q hQ0 hQ1 h128) L

end SecondRingC1

#print axioms SecondRingC1.dsum_zero
#print axioms SecondRingC1.dsum_eq
#print axioms SecondRingC1.dsum_le
#print axioms SecondRingC1.sumN_mono
#print axioms SecondRingC1.sumN_nn
#print axioms SecondRingC1.sumN_succ_ge
#print axioms SecondRingC1.c0_eq
#print axioms SecondRingC1.c1_le
#print axioms SecondRingC1.c1_c0
#print axioms SecondRingC1.hH_nn
#print axioms SecondRingC1.hH_ratio
#print axioms SecondRingC1.heat_c1_c0
