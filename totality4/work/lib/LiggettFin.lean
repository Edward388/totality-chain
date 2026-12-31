/-
  lib/LiggettFin.lean — T46 shared library (G1350, step 1): the sequence G of Liggett's linear-factor theorem
  is nonnegative, log-concave everywhere and supported exactly on [0, n+1].

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0; β ≥ 0 log-concave with β_k ≠ 0 exactly for k ≤ n; s, t > 0:
    gg n s t β k     G_k = (n+1−k) s β_k + k t β_(k−1)          (β_(−1) = 0)
    gg_lc            G_k G_(k+2) ≤ G_(k+1)²  for all k
    gg_ne_zero       G_k ≠ 0 for k ≤ n+1;  gg_zero: G_k = 0 for k > n+1
    gg_inner         the inner inequality (LibDPFin.Inner) for G — so LibLiggettULC1.ulc1 applies again
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LiggettULC1

namespace LibLiggettFin
open DetChain LibRing LibNewton YMChain LibLCConv LibPascalLC LibDPFin LibLiggettULC1 LibLCFin LibMacMahon

variable {R : Type} (K : CRing R) (O : ORing K)

def gg (n : Nat) (s t : R) (β : Nat → R) (k : Nat) : R :=
  K.add (K.mul (K.mul (castN K (n + 1 - k)) s) (β k)) (K.mul (K.mul (castN K k) t) (sh K β k))

section
variable (n : Nat) (s t : R) (β : Nat → R) (hs : Pos K O s) (ht : Pos K O t)
  (hβ0 : ∀ k, O.le K.zero (β k)) (hlβ : ∀ k, O.le (K.mul (β k) (β (k + 2))) (K.mul (β (k + 1)) (β (k + 1))))
  (hpβ : ∀ k, k ≤ n → β k ≠ K.zero) (hzβ : ∀ k, n < k → β k = K.zero)

include hs ht hβ0 in
theorem gg_nonneg (k : Nat) : O.le K.zero (gg K n s t β k) := by
  have sh0 : O.le K.zero (sh K β k) := by
    cases k with
    | zero => exact O.le_refl _
    | succ j => exact hβ0 j
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O (n + 1 - k)) hs.1) (hβ0 k)
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O k) ht.1) sh0
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ a b)

include hzβ in
theorem gg_zero (k : Nat) (hk : n + 1 < k) : gg K n s t β k = K.zero := by
  obtain ⟨j, hj⟩ := exists_add (show n + 2 ≤ k from hk)
  subst hj
  rw [show n + 2 + j = (n + 1 + j) + 1 by lib_nat]
  show K.add (K.mul (K.mul (castN K (n + 1 - (n + 1 + j + 1))) s) (β (n + 1 + j + 1)))
    (K.mul (K.mul (castN K (n + 1 + j + 1)) t) (β (n + 1 + j))) = K.zero
  rw [hzβ (n + 1 + j + 1) (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) j))),
    hzβ (n + 1 + j) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) j))]
  lib_ring

include hs ht hβ0 hlβ hpβ hzβ in
/-- G is log-concave at every k. -/
theorem gg_lc (k : Nat) :
    O.le (K.mul (gg K n s t β k) (gg K n s t β (k + 2))) (K.mul (gg K n s t β (k + 1)) (gg K n s t β (k + 1))) := by
  cases Nat.lt_or_ge k n with
  | inl h =>
    obtain ⟨q, hq⟩ := exists_add (show k + 1 ≤ n from h)
    subst hq
    have hi : Inner K O β := fun x t w => lc_inner_fin K O β (k + 1 + q) hβ0 hpβ hzβ hlβ x t w
    have u := ulc1 K O β hβ0 hi s t hs.1 ht.1 k q
    have e0 : k + 1 + q + 1 - k = q + 2 := by
      rw [show k + 1 + q + 1 = k + (q + 2) by lib_nat]; exact sub_left' k (q + 2)
    have e1 : k + 1 + q + 1 - (k + 1) = q + 1 := by
      rw [show k + 1 + q + 1 = (k + 1) + (q + 1) by lib_nat]; exact sub_left' (k + 1) (q + 1)
    have e2 : k + 1 + q + 1 - (k + 2) = q := by
      rw [show k + 1 + q + 1 = (k + 2) + q by lib_nat]; exact sub_left' (k + 2) q
    unfold gg
    rw [e0, e1, e2]
    exact u
  | inr h =>
    rw [gg_zero K n s t β hzβ (k + 2) (Nat.succ_lt_succ (Nat.lt_succ_of_le h))]
    exact congr_le K O (by lib_ring) rfl (sq_nonneg' K O (gg K n s t β (k + 1)))

end

theorem pos_mul' (a b : R) (ha : Pos K O a) (hb : Pos K O b) : Pos K O (K.mul a b) :=
  ⟨O.mul_nonneg _ _ ha.1 hb.1, fun h => hb.2 (O.pos_mul_eq_zero _ _ ha.1 ha.2 h)⟩

theorem add_ne_zero' (a b : R) (ha : Pos K O a) (hb : O.le K.zero b) : K.add a b ≠ K.zero := by
  intro h
  have l := O.add_le_add _ _ _ _ (O.le_refl a) hb
  rw [show K.add a K.zero = a by lib_ring, h] at l
  exact ha.2 (O.le_antisymm _ _ l ha.1)

section
variable (n : Nat) (s t : R) (β : Nat → R) (hs : Pos K O s) (ht : Pos K O t)
  (hβ0 : ∀ k, O.le K.zero (β k)) (hlβ : ∀ k, O.le (K.mul (β k) (β (k + 2))) (K.mul (β (k + 1)) (β (k + 1))))
  (hpβ : ∀ k, k ≤ n → β k ≠ K.zero) (hzβ : ∀ k, n < k → β k = K.zero)

include hs ht hβ0 hpβ in
theorem gg_ne_zero (h10 : K.one ≠ K.zero) (k : Nat) (hk : k ≤ n + 1) : gg K n s t β k ≠ K.zero := by
  cases Nat.lt_or_ge k (n + 1) with
  | inl h =>
    obtain ⟨e, he⟩ := exists_add (show k ≤ n from Nat.le_of_lt_succ h)
    have p := pos_mul' K O _ _ (pos_mul' K O _ _ (LibLCHeat.castN_succ_pos K O h10 e) hs) ⟨hβ0 k, hpβ k (Nat.le_of_lt_succ h)⟩
    have e1 : n + 1 - k = e + 1 := by rw [he, show k + e + 1 = k + (e + 1) by lib_nat]; exact sub_left' k (e + 1)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O k) ht.1)
      (show O.le K.zero (sh K β k) by cases k with | zero => exact O.le_refl _ | succ j => exact hβ0 j)
    unfold gg; rw [e1]
    exact add_ne_zero' K O _ _ p b
  | inr h =>
    have hk' : k = n + 1 := Nat.le_antisymm hk h
    subst hk'
    have p := pos_mul' K O _ _ (pos_mul' K O _ _ (LibLCHeat.castN_succ_pos K O h10 n) ht) ⟨hβ0 n, hpβ n (Nat.le_refl n)⟩
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O (n + 1 - (n + 1))) hs.1) (hβ0 (n + 1))
    unfold gg
    show K.add (K.mul (K.mul (castN K (n + 1 - (n + 1))) s) (β (n + 1))) (K.mul (K.mul (castN K (n + 1)) t) (β n)) ≠ K.zero
    rw [show K.add (K.mul (K.mul (castN K (n + 1 - (n + 1))) s) (β (n + 1))) (K.mul (K.mul (castN K (n + 1)) t) (β n))
      = K.add (K.mul (K.mul (castN K (n + 1)) t) (β n)) (K.mul (K.mul (castN K (n + 1 - (n + 1))) s) (β (n + 1))) by lib_ring]
    exact add_ne_zero' K O _ _ p a

include hs ht hβ0 hlβ hpβ hzβ in
/-- G satisfies the inner inequality, so LibLiggettULC1.ulc1 applies to it again. -/
theorem gg_inner (h10 : K.one ≠ K.zero) : Inner K O (gg K n s t β) := fun x t' w =>
  lc_inner_fin K O (gg K n s t β) (n + 1) (gg_nonneg K O n s t β hs ht hβ0)
    (fun k hk => gg_ne_zero K O n s t β hs ht hβ0 hpβ h10 k hk) (fun k hk => gg_zero K n s t β hzβ k hk)
    (gg_lc K O n s t β hs ht hβ0 hlβ hpβ hzβ) x t' w

end

end LibLiggettFin

#print axioms LibLiggettFin.gg_nonneg
#print axioms LibLiggettFin.gg_zero
#print axioms LibLiggettFin.gg_lc
#print axioms LibLiggettFin.gg_ne_zero
#print axioms LibLiggettFin.gg_inner

#print axioms LibLiggettFin.pos_mul'
#print axioms LibLiggettFin.add_ne_zero'
