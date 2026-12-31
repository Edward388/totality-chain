/-
  lib/LiggettULC1.lean — T46 shared library (G1346): Liggett's theorem for a linear factor (m = 1).

  Ordered commutative ring (YMChain.ORing). For y_k = C(n,k) β_k and z = (s, t) ⋆ y one has (n+1) z_k = C(n+1,k) G_k with
  G_k = (n+1−k) s β_k + k t β_(k−1); so z_k / C(n+1,k) is log-concave iff G is. Here, with k = m+1, n = m+q+1:
    lig_core      G_(k−1) G_(k+1) ≤ G_k², from the exact identity
                  G_k² − G_(k−1) G_(k+1) = q(q+2) s² (b2² − b1 b3) + m(m+2) t² (b1² − b0 b2) + m q s t (b1 b2 − b0 b3) + (s b2 − t b1)²
                  (b0..b3 = β_(k−2..k+1), Q, M ∈ R in place of q, m)
    ulc1          the same for a sequence β ≥ 0 with the inner inequality (LibDPFin.Inner), all m, q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DPFin

namespace LibLiggettULC1
open DetChain LibRing LibNewton YMChain LibLCConv LibPascalLC LibDPFin

variable {R : Type} (K : CRing R) (O : ORing K)

theorem lig_identity (Q M s t b0 b1 b2 b3 : R) :
    sub K (K.mul (K.add (K.mul (K.mul (K.add Q K.one) s) b2) (K.mul (K.mul (K.add M K.one) t) b1))
            (K.add (K.mul (K.mul (K.add Q K.one) s) b2) (K.mul (K.mul (K.add M K.one) t) b1)))
      (K.mul (K.add (K.mul (K.mul (K.add Q (K.add K.one K.one)) s) b1) (K.mul (K.mul M t) b0))
             (K.add (K.mul (K.mul Q s) b3) (K.mul (K.mul (K.add M (K.add K.one K.one)) t) b2)))
    = K.add (K.add (K.mul (K.mul (K.mul Q (K.add Q (K.add K.one K.one))) (K.mul s s)) (sub K (K.mul b2 b2) (K.mul b1 b3)))
                   (K.mul (K.mul (K.mul M (K.add M (K.add K.one K.one))) (K.mul t t)) (sub K (K.mul b1 b1) (K.mul b0 b2))))
            (K.add (K.mul (K.mul (K.mul M Q) (K.mul s t)) (sub K (K.mul b1 b2) (K.mul b0 b3)))
                   (K.mul (sub K (K.mul s b2) (K.mul t b1)) (sub K (K.mul s b2) (K.mul t b1)))) := by
  unfold sub; lib_ring

theorem sq_nonneg' (x : R) : O.le K.zero (K.mul x x) := by
  cases O.le_total K.zero x with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have h' : O.le K.zero (K.neg x) := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x))
      exact congr_le K O (by lib_ring) (by lib_ring) this
    exact congr_le K O rfl (by lib_ring) (O.mul_nonneg _ _ h' h')

/-- **Core inequality** G_(k−1) G_(k+1) ≤ G_k². -/
theorem lig_core (Q M s t b0 b1 b2 b3 : R) (hQ : O.le K.zero Q) (hM : O.le K.zero M)
    (hs : O.le K.zero s) (ht : O.le K.zero t)
    (h1 : O.le (K.mul b1 b3) (K.mul b2 b2)) (h2 : O.le (K.mul b0 b2) (K.mul b1 b1)) (h3 : O.le (K.mul b0 b3) (K.mul b1 b2)) :
    O.le (K.mul (K.add (K.mul (K.mul (K.add Q (K.add K.one K.one)) s) b1) (K.mul (K.mul M t) b0))
             (K.add (K.mul (K.mul Q s) b3) (K.mul (K.mul (K.add M (K.add K.one K.one)) t) b2)))
      (K.mul (K.add (K.mul (K.mul (K.add Q K.one) s) b2) (K.mul (K.mul (K.add M K.one) t) b1))
             (K.add (K.mul (K.mul (K.add Q K.one) s) b2) (K.mul (K.mul (K.add M K.one) t) b1))) := by
  apply le_of_sub_nonneg K O
  rw [lig_identity]
  have one0 := LibLCHeat.zero_le_one K O
  have two0 : O.le K.zero (K.add K.one K.one) := congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ one0 one0)
  have Q2 : O.le K.zero (K.add Q (K.add K.one K.one)) := congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hQ two0)
  have M2 : O.le K.zero (K.add M (K.add K.one K.one)) := congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hM two0)
  have t1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hQ Q2) (O.mul_nonneg _ _ hs hs)) (sub_nonneg_of_le K O _ _ h1)
  have t2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hM M2) (O.mul_nonneg _ _ ht ht)) (sub_nonneg_of_le K O _ _ h2)
  have t3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hM hQ) (O.mul_nonneg _ _ hs ht)) (sub_nonneg_of_le K O _ _ h3)
  have t4 := sq_nonneg' K O (sub K (K.mul s b2) (K.mul t b1))
  have z := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) (O.add_le_add _ _ _ _ t3 t4)
  exact congr_le K O (by lib_ring) rfl z

/-- **Liggett, linear factor**: β ≥ 0 with the inner inequality, s, t ≥ 0, k = m+1, n = m+q+1,
    G_k = (n+1−k) s β_k + k t β_(k−1) (β_(−1) = 0):  G_(k−1) G_(k+1) ≤ G_k². -/
theorem ulc1 (β : Nat → R) (hβ0 : ∀ k, O.le K.zero (β k)) (hi : Inner K O β) (s t : R)
    (hs : O.le K.zero s) (ht : O.le K.zero t) (m q : Nat) :
    O.le (K.mul (K.add (K.mul (K.mul (castN K (q + 2)) s) (β m)) (K.mul (K.mul (castN K m) t) (sh K β m)))
             (K.add (K.mul (K.mul (castN K q) s) (β (m + 2))) (K.mul (K.mul (castN K (m + 2)) t) (β (m + 1)))))
      (K.mul (K.add (K.mul (K.mul (castN K (q + 1)) s) (β (m + 1))) (K.mul (K.mul (castN K (m + 1)) t) (β m)))
             (K.add (K.mul (K.mul (castN K (q + 1)) s) (β (m + 1))) (K.mul (K.mul (castN K (m + 1)) t) (β m)))) := by
  have cq : ∀ q : Nat, castN K (q + 1) = K.add (castN K q) K.one := fun q => by
    show K.add K.one (castN K q) = _; lib_ring
  have cq2 : ∀ q : Nat, castN K (q + 2) = K.add (castN K q) (K.add K.one K.one) := fun q => by
    show K.add K.one (K.add K.one (castN K q)) = _; lib_ring
  rw [cq2, cq2, cq, cq]
  have h1 : O.le (K.mul (β m) (β (m + 2))) (K.mul (β (m + 1)) (β (m + 1))) := by
    have := hi m 1 0; exact this
  have core := fun b0 (h2 : O.le (K.mul b0 (β (m + 1))) (K.mul (β m) (β m)))
      (h3 : O.le (K.mul b0 (β (m + 2))) (K.mul (β m) (β (m + 1)))) =>
    lig_core K O (castN K q) (castN K m) s t b0 (β m) (β (m + 1)) (β (m + 2))
      (LibLCHeat.castN_nonneg K O q) (LibLCHeat.castN_nonneg K O m) hs ht h1 h2 h3
  cases m with
  | zero =>
    have z1 : O.le (K.mul K.zero (β (0 + 1))) (K.mul (β 0) (β 0)) :=
      congr_le K O (by lib_ring) rfl (O.mul_nonneg _ _ (hβ0 0) (hβ0 0))
    have z2 : O.le (K.mul K.zero (β (0 + 2))) (K.mul (β 0) (β (0 + 1))) :=
      congr_le K O (by lib_ring) rfl (O.mul_nonneg _ _ (hβ0 0) (hβ0 1))
    exact core K.zero z1 z2
  | succ j =>
    have l2 : O.le (K.mul (β j) (β (j + 1 + 1))) (K.mul (β (j + 1)) (β (j + 1))) := hi j 1 0
    have l3 : O.le (K.mul (β j) (β (j + 1 + 2))) (K.mul (β (j + 1)) (β (j + 1 + 1))) := hi j 1 1
    exact core (β j) l2 l3

end LibLiggettULC1

#print axioms LibLiggettULC1.lig_identity
#print axioms LibLiggettULC1.lig_core
#print axioms LibLiggettULC1.ulc1

#print axioms LibLiggettULC1.sq_nonneg'
