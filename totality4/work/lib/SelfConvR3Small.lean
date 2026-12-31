/-
  lib/SelfConvR3Small.lean — T46 shared library (G1374e / G1338 r = 3): exact certificates for n = 0..4.

  X_k = C(k+2,2) A_k, S = X ⋆ X, dl A a b = A_a A_b − A_(a−1) A_(b+1) (≥ 0 for a ≤ b when A is log-concave).
  For n = 0..4, c1 S_(n+1)² − c2 S_n S_(n+2) (c1 : c2 = C(n+5,5)C(n+7,5) : C(n+6,5)²) is an explicit nonnegative
  combination of A_p A_q · dl a b and dl · dl terms (LP certificates, generator r2/gen3.py), hence S_n / C(n+5,5) is log-concave for n ≤ 4.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DPFin
import lib.LCHeat
import lib.RingZ
import lib.Binom

namespace LibSelfConvR3Small
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def X (A : Nat → R) (k : Nat) : R := K.mul (castN K (LibBinom.C (k + 2) 2)) (A k)
def S (A : Nat → R) (n : Nat) : R := LibNewton.cv K (X K A) (X K A) n
def dl (A : Nat → R) (a b : Nat) : R := sub K (K.mul (A a) (A b)) (K.mul (A (a - 1)) (A (b + 1)))

theorem castN_nonneg (n : Nat) : O.le K.zero (castN K n) := LibLCHeat.castN_nonneg K O n

theorem add_nn (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem dl_nn (A : Nat → R) (hi : LibDPFin.Inner K O A) (a w : Nat) : O.le K.zero (dl K A (a + 1) (a + 1 + w)) := by
  have h := hi a 1 w
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.mul (A a) (A (a + 1 + 1 + w)))))
  unfold dl sub
  rw [show a + 1 - 1 = a from rfl, show a + 1 + w + 1 = a + 1 + 1 + w by lib_nat]
  exact congr_le K O (by lib_ring) (by lib_ring) h2

theorem le_of_sub_nn (x y : R) (h : O.le K.zero (sub K x y)) : O.le y x :=
  congr_le K O (by lib_ring) (by unfold sub; lib_ring) (O.add_le_add _ _ _ _ h (O.le_refl y))

theorem r2_identity0 (A : Nat → R) :
    sub K (K.mul (castN K 7) (K.mul (S K A 1) (S K A 1))) (K.mul (castN K 12) (K.mul (S K A 0) (S K A 2)))
      = (K.mul (castN K 144) (K.mul (K.mul (A 0) (A 0)) (dl K A 1 1))) := by
  rw [show S K A 0 = (K.mul (X K A 0) (X K A 0)) from rfl, show S K A 1 = (K.add (K.mul (X K A 0) (X K A 1)) (K.mul (X K A 1) (X K A 0))) from rfl, show S K A 2 = (K.add (K.mul (X K A 0) (X K A 2)) (K.add (K.mul (X K A 1) (X K A 1)) (K.mul (X K A 2) (X K A 0)))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [show LibBinom.C 2 2 = 1 from rfl, show LibBinom.C 3 2 = 3 from rfl, show LibBinom.C 4 2 = 6 from rfl]
  lib_ringz

/-- r = 3, n = 0: 12 S_0 S_2 ≤ 7 S_1², S = X ⋆ X, X_k = C(k+2,2) A_k. -/
theorem r2_small0 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 12) (K.mul (S K A 0) (S K A 2))) (K.mul (castN K 7) (K.mul (S K A 1) (S K A 1))) :=
  le_of_sub_nn K O _ _ (r2_identity0 K A ▸ (O.mul_nonneg _ _ (castN_nonneg K O 144) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 0 0))))

theorem r2_identity1 (A : Nat → R) :
    sub K (K.mul (castN K 16) (K.mul (S K A 2) (S K A 2))) (K.mul (castN K 21) (K.mul (S K A 1) (S K A 3)))
      = (K.add (K.add (K.mul (castN K 1512) (K.mul (K.mul (A 0) (A 1)) (dl K A 1 2))) (K.mul (castN K 1008) (K.mul (K.mul (A 0) (A 0)) (dl K A 2 2)))) (K.mul (castN K 1296) (K.mul (dl K A 1 1) (dl K A 1 1)))) := by
  rw [show S K A 1 = (K.add (K.mul (X K A 0) (X K A 1)) (K.mul (X K A 1) (X K A 0))) from rfl, show S K A 2 = (K.add (K.mul (X K A 0) (X K A 2)) (K.add (K.mul (X K A 1) (X K A 1)) (K.mul (X K A 2) (X K A 0)))) from rfl, show S K A 3 = (K.add (K.mul (X K A 0) (X K A 3)) (K.add (K.mul (X K A 1) (X K A 2)) (K.add (K.mul (X K A 2) (X K A 1)) (K.mul (X K A 3) (X K A 0))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [show LibBinom.C 2 2 = 1 from rfl, show LibBinom.C 3 2 = 3 from rfl, show LibBinom.C 4 2 = 6 from rfl, show LibBinom.C 5 2 = 10 from rfl]
  lib_ringz

/-- r = 3, n = 1: 21 S_1 S_3 ≤ 16 S_2², S = X ⋆ X, X_k = C(k+2,2) A_k. -/
theorem r2_small1 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 21) (K.mul (S K A 1) (S K A 3))) (K.mul (castN K 16) (K.mul (S K A 2) (S K A 2))) :=
  le_of_sub_nn K O _ _ (r2_identity1 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 1512) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 0 1))) (O.mul_nonneg _ _ (castN_nonneg K O 1008) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 1296) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 0 0)))))

theorem r2_identity2 (A : Nat → R) :
    sub K (K.mul (castN K 27) (K.mul (S K A 3) (S K A 3))) (K.mul (castN K 32) (K.mul (S K A 2) (S K A 4)))
      = (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 7344) (K.mul (K.mul (A 1) (A 2)) (dl K A 1 2))) (K.mul (castN K 720) (K.mul (K.mul (A 0) (A 2)) (dl K A 1 3)))) (K.mul (castN K 3456) (K.mul (K.mul (A 1) (A 1)) (dl K A 2 2)))) (K.mul (castN K 8640) (K.mul (K.mul (A 0) (A 1)) (dl K A 2 3)))) (K.mul (castN K 10800) (K.mul (K.mul (A 0) (A 0)) (dl K A 3 3)))) (K.mul (castN K 13824) (K.mul (dl K A 1 1) (dl K A 2 2)))) := by
  rw [show S K A 2 = (K.add (K.mul (X K A 0) (X K A 2)) (K.add (K.mul (X K A 1) (X K A 1)) (K.mul (X K A 2) (X K A 0)))) from rfl, show S K A 3 = (K.add (K.mul (X K A 0) (X K A 3)) (K.add (K.mul (X K A 1) (X K A 2)) (K.add (K.mul (X K A 2) (X K A 1)) (K.mul (X K A 3) (X K A 0))))) from rfl, show S K A 4 = (K.add (K.mul (X K A 0) (X K A 4)) (K.add (K.mul (X K A 1) (X K A 3)) (K.add (K.mul (X K A 2) (X K A 2)) (K.add (K.mul (X K A 3) (X K A 1)) (K.mul (X K A 4) (X K A 0)))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [show LibBinom.C 2 2 = 1 from rfl, show LibBinom.C 3 2 = 3 from rfl, show LibBinom.C 4 2 = 6 from rfl, show LibBinom.C 5 2 = 10 from rfl, show LibBinom.C 6 2 = 15 from rfl]
  lib_ringz

/-- r = 3, n = 2: 32 S_2 S_4 ≤ 27 S_3², S = X ⋆ X, X_k = C(k+2,2) A_k. -/
theorem r2_small2 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 32) (K.mul (S K A 2) (S K A 4))) (K.mul (castN K 27) (K.mul (S K A 3) (S K A 3))) :=
  le_of_sub_nn K O _ _ (r2_identity2 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 7344) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 0 1))) (O.mul_nonneg _ _ (castN_nonneg K O 720) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 0 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 3456) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 8640) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 1 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 10800) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 13824) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 1 0)))))

theorem r2_identity3 (A : Nat → R) :
    sub K (K.mul (castN K 8) (K.mul (S K A 4) (S K A 4))) (K.mul (castN K 9) (K.mul (S K A 3) (S K A 5)))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 4320) (K.mul (K.mul (A 3) (A 3)) (dl K A 1 1))) (K.mul (castN K 1728) (K.mul (K.mul (A 0) (A 3)) (dl K A 1 4)))) (K.mul (castN K 10368) (K.mul (K.mul (A 2) (A 2)) (dl K A 2 2)))) (K.mul (castN K 6048) (K.mul (K.mul (A 1) (A 2)) (dl K A 2 3)))) (K.mul (castN K 5832) (K.mul (K.mul (A 1) (A 1)) (dl K A 3 3)))) (K.mul (castN K 13608) (K.mul (K.mul (A 0) (A 1)) (dl K A 3 4)))) (K.mul (castN K 5832) (K.mul (K.mul (A 0) (A 0)) (dl K A 4 4)))) (K.mul (castN K 17280) (K.mul (dl K A 1 1) (dl K A 3 3)))) (K.mul (castN K 1368) (K.mul (dl K A 1 3) (dl K A 1 3)))) := by
  rw [show S K A 3 = (K.add (K.mul (X K A 0) (X K A 3)) (K.add (K.mul (X K A 1) (X K A 2)) (K.add (K.mul (X K A 2) (X K A 1)) (K.mul (X K A 3) (X K A 0))))) from rfl, show S K A 4 = (K.add (K.mul (X K A 0) (X K A 4)) (K.add (K.mul (X K A 1) (X K A 3)) (K.add (K.mul (X K A 2) (X K A 2)) (K.add (K.mul (X K A 3) (X K A 1)) (K.mul (X K A 4) (X K A 0)))))) from rfl, show S K A 5 = (K.add (K.mul (X K A 0) (X K A 5)) (K.add (K.mul (X K A 1) (X K A 4)) (K.add (K.mul (X K A 2) (X K A 3)) (K.add (K.mul (X K A 3) (X K A 2)) (K.add (K.mul (X K A 4) (X K A 1)) (K.mul (X K A 5) (X K A 0))))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [show LibBinom.C 2 2 = 1 from rfl, show LibBinom.C 3 2 = 3 from rfl, show LibBinom.C 4 2 = 6 from rfl, show LibBinom.C 5 2 = 10 from rfl, show LibBinom.C 6 2 = 15 from rfl, show LibBinom.C 7 2 = 21 from rfl]
  lib_ringz

/-- r = 3, n = 3: 9 S_3 S_5 ≤ 8 S_4², S = X ⋆ X, X_k = C(k+2,2) A_k. -/
theorem r2_small3 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 9) (K.mul (S K A 3) (S K A 5))) (K.mul (castN K 8) (K.mul (S K A 4) (S K A 4))) :=
  le_of_sub_nn K O _ _ (r2_identity3 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 4320) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 0 0))) (O.mul_nonneg _ _ (castN_nonneg K O 1728) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 3)) (dl_nn K O A hi 0 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 10368) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 2)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 6048) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 1 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 5832) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 13608) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 5832) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 17280) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 1368) (O.mul_nonneg _ _ (dl_nn K O A hi 0 2) (dl_nn K O A hi 0 2)))))

theorem r2_identity4 (A : Nat → R) :
    sub K (K.mul (castN K 11) (K.mul (S K A 5) (S K A 5))) (K.mul (castN K 12) (K.mul (S K A 4) (S K A 6)))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 14112) (K.mul (K.mul (A 2) (A 4)) (dl K A 1 3))) (K.mul (castN K 4032) (K.mul (K.mul (A 0) (A 4)) (dl K A 1 5)))) (K.mul (castN K 37440) (K.mul (K.mul (A 3) (A 3)) (dl K A 2 2)))) (K.mul (castN K 4896) (K.mul (K.mul (A 1) (A 3)) (dl K A 2 4)))) (K.mul (castN K 43200) (K.mul (K.mul (A 2) (A 2)) (dl K A 3 3)))) (K.mul (castN K 18432) (K.mul (K.mul (A 1) (A 2)) (dl K A 3 4)))) (K.mul (castN K 24192) (K.mul (K.mul (A 0) (A 2)) (dl K A 3 5)))) (K.mul (castN K 35136) (K.mul (K.mul (A 1) (A 1)) (dl K A 4 4)))) (K.mul (castN K 40320) (K.mul (K.mul (A 0) (A 1)) (dl K A 4 5)))) (K.mul (castN K 16128) (K.mul (K.mul (A 0) (A 0)) (dl K A 5 5)))) (K.mul (castN K 50688) (K.mul (dl K A 1 1) (dl K A 4 4)))) (K.mul (castN K 36000) (K.mul (dl K A 1 2) (dl K A 3 4)))) (K.mul (castN K 3276) (K.mul (dl K A 1 4) (dl K A 1 4)))) (K.mul (castN K 34560) (K.mul (dl K A 2 2) (dl K A 3 3)))) := by
  rw [show S K A 4 = (K.add (K.mul (X K A 0) (X K A 4)) (K.add (K.mul (X K A 1) (X K A 3)) (K.add (K.mul (X K A 2) (X K A 2)) (K.add (K.mul (X K A 3) (X K A 1)) (K.mul (X K A 4) (X K A 0)))))) from rfl, show S K A 5 = (K.add (K.mul (X K A 0) (X K A 5)) (K.add (K.mul (X K A 1) (X K A 4)) (K.add (K.mul (X K A 2) (X K A 3)) (K.add (K.mul (X K A 3) (X K A 2)) (K.add (K.mul (X K A 4) (X K A 1)) (K.mul (X K A 5) (X K A 0))))))) from rfl, show S K A 6 = (K.add (K.mul (X K A 0) (X K A 6)) (K.add (K.mul (X K A 1) (X K A 5)) (K.add (K.mul (X K A 2) (X K A 4)) (K.add (K.mul (X K A 3) (X K A 3)) (K.add (K.mul (X K A 4) (X K A 2)) (K.add (K.mul (X K A 5) (X K A 1)) (K.mul (X K A 6) (X K A 0)))))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [show LibBinom.C 2 2 = 1 from rfl, show LibBinom.C 3 2 = 3 from rfl, show LibBinom.C 4 2 = 6 from rfl, show LibBinom.C 5 2 = 10 from rfl, show LibBinom.C 6 2 = 15 from rfl, show LibBinom.C 7 2 = 21 from rfl, show LibBinom.C 8 2 = 28 from rfl]
  lib_ringz

/-- r = 3, n = 4: 12 S_4 S_6 ≤ 11 S_5², S = X ⋆ X, X_k = C(k+2,2) A_k. -/
theorem r2_small4 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 12) (K.mul (S K A 4) (S K A 6))) (K.mul (castN K 11) (K.mul (S K A 5) (S K A 5))) :=
  le_of_sub_nn K O _ _ (r2_identity4 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 14112) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 4)) (dl_nn K O A hi 0 2))) (O.mul_nonneg _ _ (castN_nonneg K O 4032) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 4)) (dl_nn K O A hi 0 4)))) (O.mul_nonneg _ _ (castN_nonneg K O 37440) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 4896) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 3)) (dl_nn K O A hi 1 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 43200) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 2)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 18432) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 24192) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 2 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 35136) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 40320) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 3 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 16128) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 4 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 50688) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 36000) (O.mul_nonneg _ _ (dl_nn K O A hi 0 1) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 3276) (O.mul_nonneg _ _ (dl_nn K O A hi 0 3) (dl_nn K O A hi 0 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 34560) (O.mul_nonneg _ _ (dl_nn K O A hi 1 0) (dl_nn K O A hi 2 0)))))

end LibSelfConvR3Small

#print axioms LibSelfConvR3Small.dl_nn
#print axioms LibSelfConvR3Small.le_of_sub_nn
#print axioms LibSelfConvR3Small.r2_identity0
#print axioms LibSelfConvR3Small.r2_small0
#print axioms LibSelfConvR3Small.r2_identity1
#print axioms LibSelfConvR3Small.r2_small1
#print axioms LibSelfConvR3Small.r2_identity2
#print axioms LibSelfConvR3Small.r2_small2
#print axioms LibSelfConvR3Small.r2_identity3
#print axioms LibSelfConvR3Small.r2_small3
#print axioms LibSelfConvR3Small.r2_identity4
#print axioms LibSelfConvR3Small.r2_small4

#print axioms LibSelfConvR3Small.castN_nonneg
#print axioms LibSelfConvR3Small.add_nn
