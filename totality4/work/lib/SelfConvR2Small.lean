/-
  lib/SelfConvR2Small.lean — T46 shared library (G1374b / G1338 r = 2): exact certificates for n = 0..6.

  X_k = (k+1) A_k, S = X ⋆ X, dl A a b = A_a A_b − A_(a−1) A_(b+1) (≥ 0 for a ≤ b when A is log-concave).
  For n = 0..6, c1 S_(n+1)² − c2 S_n S_(n+2) (c1 : c2 = C(n+3,3)C(n+5,3) : C(n+4,3)²) is an explicit nonnegative
  combination of A_p A_q · dl a b and dl · dl terms (LP certificates, generator r2/gen.py), hence S_n / C(n+3,3) is log-concave for n ≤ 6.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DPFin
import lib.LCHeat
import lib.RingZ

namespace LibSelfConvR2Small
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def X (A : Nat → R) (k : Nat) : R := K.mul (castN K (k + 1)) (A k)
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
    sub K (K.mul (castN K 5) (K.mul (S K A 1) (S K A 1))) (K.mul (castN K 8) (K.mul (S K A 0) (S K A 2)))
      = (K.mul (castN K 48) (K.mul (K.mul (A 0) (A 0)) (dl K A 1 1))) := by
  rw [show S K A 0 = (K.mul (X K A 0) (X K A 0)) from rfl, show S K A 1 = (K.add (K.mul (X K A 0) (X K A 1)) (K.mul (X K A 1) (X K A 0))) from rfl, show S K A 2 = (K.add (K.mul (X K A 0) (X K A 2)) (K.add (K.mul (X K A 1) (X K A 1)) (K.mul (X K A 2) (X K A 0)))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 0: 8 S_0 S_2 ≤ 5 S_1², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small0 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 8) (K.mul (S K A 0) (S K A 2))) (K.mul (castN K 5) (K.mul (S K A 1) (S K A 1))) :=
  le_of_sub_nn K O _ _ (r2_identity0 K A ▸ (O.mul_nonneg _ _ (castN_nonneg K O 48) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 0 0))))

theorem r2_identity1 (A : Nat → R) :
    sub K (K.mul (castN K 4) (K.mul (S K A 2) (S K A 2))) (K.mul (castN K 5) (K.mul (S K A 1) (S K A 3)))
      = (K.add (K.add (K.mul (castN K 80) (K.mul (K.mul (A 0) (A 1)) (dl K A 1 2))) (K.mul (castN K 80) (K.mul (K.mul (A 0) (A 0)) (dl K A 2 2)))) (K.mul (castN K 64) (K.mul (dl K A 1 1) (dl K A 1 1)))) := by
  rw [show S K A 1 = (K.add (K.mul (X K A 0) (X K A 1)) (K.mul (X K A 1) (X K A 0))) from rfl, show S K A 2 = (K.add (K.mul (X K A 0) (X K A 2)) (K.add (K.mul (X K A 1) (X K A 1)) (K.mul (X K A 2) (X K A 0)))) from rfl, show S K A 3 = (K.add (K.mul (X K A 0) (X K A 3)) (K.add (K.mul (X K A 1) (X K A 2)) (K.add (K.mul (X K A 2) (X K A 1)) (K.mul (X K A 3) (X K A 0))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 1: 5 S_1 S_3 ≤ 4 S_2², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small1 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 5) (K.mul (S K A 1) (S K A 3))) (K.mul (castN K 4) (K.mul (S K A 2) (S K A 2))) :=
  le_of_sub_nn K O _ _ (r2_identity1 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 80) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 0 1))) (O.mul_nonneg _ _ (castN_nonneg K O 80) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 64) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 0 0)))))

theorem r2_identity2 (A : Nat → R) :
    sub K (K.mul (castN K 7) (K.mul (S K A 3) (S K A 3))) (K.mul (castN K 8) (K.mul (S K A 2) (S K A 4)))
      = (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 208) (K.mul (K.mul (A 1) (A 2)) (dl K A 1 2))) (K.mul (castN K 32) (K.mul (K.mul (A 0) (A 2)) (dl K A 1 3)))) (K.mul (castN K 80) (K.mul (K.mul (A 1) (A 1)) (dl K A 2 2)))) (K.mul (castN K 320) (K.mul (K.mul (A 0) (A 1)) (dl K A 2 3)))) (K.mul (castN K 448) (K.mul (K.mul (A 0) (A 0)) (dl K A 3 3)))) (K.mul (castN K 432) (K.mul (dl K A 1 1) (dl K A 2 2)))) := by
  rw [show S K A 2 = (K.add (K.mul (X K A 0) (X K A 2)) (K.add (K.mul (X K A 1) (X K A 1)) (K.mul (X K A 2) (X K A 0)))) from rfl, show S K A 3 = (K.add (K.mul (X K A 0) (X K A 3)) (K.add (K.mul (X K A 1) (X K A 2)) (K.add (K.mul (X K A 2) (X K A 1)) (K.mul (X K A 3) (X K A 0))))) from rfl, show S K A 4 = (K.add (K.mul (X K A 0) (X K A 4)) (K.add (K.mul (X K A 1) (X K A 3)) (K.add (K.mul (X K A 2) (X K A 2)) (K.add (K.mul (X K A 3) (X K A 1)) (K.mul (X K A 4) (X K A 0)))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 2: 8 S_2 S_4 ≤ 7 S_3², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small2 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 8) (K.mul (S K A 2) (S K A 4))) (K.mul (castN K 7) (K.mul (S K A 3) (S K A 3))) :=
  le_of_sub_nn K O _ _ (r2_identity2 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 208) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 0 1))) (O.mul_nonneg _ _ (castN_nonneg K O 32) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 0 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 80) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 320) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 1 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 448) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 432) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 1 0)))))

theorem r2_identity3 (A : Nat → R) :
    sub K (K.mul (castN K 32) (K.mul (S K A 4) (S K A 4))) (K.mul (castN K 35) (K.mul (S K A 3) (S K A 5)))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 960) (K.mul (K.mul (A 3) (A 3)) (dl K A 1 1))) (K.mul (castN K 720) (K.mul (K.mul (A 0) (A 3)) (dl K A 1 4)))) (K.mul (castN K 2592) (K.mul (K.mul (A 2) (A 2)) (dl K A 2 2)))) (K.mul (castN K 1728) (K.mul (K.mul (A 1) (A 2)) (dl K A 2 3)))) (K.mul (castN K 912) (K.mul (K.mul (A 1) (A 1)) (dl K A 3 3)))) (K.mul (castN K 5040) (K.mul (K.mul (A 0) (A 1)) (dl K A 3 4)))) (K.mul (castN K 2640) (K.mul (K.mul (A 0) (A 0)) (dl K A 4 4)))) (K.mul (castN K 5760) (K.mul (dl K A 1 1) (dl K A 3 3)))) (K.mul (castN K 560) (K.mul (dl K A 1 3) (dl K A 1 3)))) := by
  rw [show S K A 3 = (K.add (K.mul (X K A 0) (X K A 3)) (K.add (K.mul (X K A 1) (X K A 2)) (K.add (K.mul (X K A 2) (X K A 1)) (K.mul (X K A 3) (X K A 0))))) from rfl, show S K A 4 = (K.add (K.mul (X K A 0) (X K A 4)) (K.add (K.mul (X K A 1) (X K A 3)) (K.add (K.mul (X K A 2) (X K A 2)) (K.add (K.mul (X K A 3) (X K A 1)) (K.mul (X K A 4) (X K A 0)))))) from rfl, show S K A 5 = (K.add (K.mul (X K A 0) (X K A 5)) (K.add (K.mul (X K A 1) (X K A 4)) (K.add (K.mul (X K A 2) (X K A 3)) (K.add (K.mul (X K A 3) (X K A 2)) (K.add (K.mul (X K A 4) (X K A 1)) (K.mul (X K A 5) (X K A 0))))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 3: 35 S_3 S_5 ≤ 32 S_4², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small3 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 35) (K.mul (S K A 3) (S K A 5))) (K.mul (castN K 32) (K.mul (S K A 4) (S K A 4))) :=
  le_of_sub_nn K O _ _ (r2_identity3 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 960) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 0 0))) (O.mul_nonneg _ _ (castN_nonneg K O 720) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 3)) (dl_nn K O A hi 0 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 2592) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 2)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 1728) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 1 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 912) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 5040) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 2640) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 5760) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 560) (O.mul_nonneg _ _ (dl_nn K O A hi 0 2) (dl_nn K O A hi 0 2)))))

theorem r2_identity4 (A : Nat → R) :
    sub K (K.mul (castN K 15) (K.mul (S K A 5) (S K A 5))) (K.mul (castN K 16) (K.mul (S K A 4) (S K A 6)))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 736) (K.mul (K.mul (A 2) (A 4)) (dl K A 1 3))) (K.mul (castN K 384) (K.mul (K.mul (A 0) (A 4)) (dl K A 1 5)))) (K.mul (castN K 2016) (K.mul (K.mul (A 3) (A 3)) (dl K A 2 2)))) (K.mul (castN K 448) (K.mul (K.mul (A 1) (A 3)) (dl K A 2 4)))) (K.mul (castN K 2240) (K.mul (K.mul (A 2) (A 2)) (dl K A 3 3)))) (K.mul (castN K 896) (K.mul (K.mul (A 1) (A 2)) (dl K A 3 4)))) (K.mul (castN K 2016) (K.mul (K.mul (A 0) (A 2)) (dl K A 3 5)))) (K.mul (castN K 1632) (K.mul (K.mul (A 1) (A 1)) (dl K A 4 4)))) (K.mul (castN K 3584) (K.mul (K.mul (A 0) (A 1)) (dl K A 4 5)))) (K.mul (castN K 1856) (K.mul (K.mul (A 0) (A 0)) (dl K A 5 5)))) (K.mul (castN K 4064) (K.mul (dl K A 1 1) (dl K A 4 4)))) (K.mul (castN K 2560) (K.mul (dl K A 1 2) (dl K A 3 4)))) (K.mul (castN K 304) (K.mul (dl K A 1 4) (dl K A 1 4)))) (K.mul (castN K 2080) (K.mul (dl K A 2 2) (dl K A 3 3)))) := by
  rw [show S K A 4 = (K.add (K.mul (X K A 0) (X K A 4)) (K.add (K.mul (X K A 1) (X K A 3)) (K.add (K.mul (X K A 2) (X K A 2)) (K.add (K.mul (X K A 3) (X K A 1)) (K.mul (X K A 4) (X K A 0)))))) from rfl, show S K A 5 = (K.add (K.mul (X K A 0) (X K A 5)) (K.add (K.mul (X K A 1) (X K A 4)) (K.add (K.mul (X K A 2) (X K A 3)) (K.add (K.mul (X K A 3) (X K A 2)) (K.add (K.mul (X K A 4) (X K A 1)) (K.mul (X K A 5) (X K A 0))))))) from rfl, show S K A 6 = (K.add (K.mul (X K A 0) (X K A 6)) (K.add (K.mul (X K A 1) (X K A 5)) (K.add (K.mul (X K A 2) (X K A 4)) (K.add (K.mul (X K A 3) (X K A 3)) (K.add (K.mul (X K A 4) (X K A 2)) (K.add (K.mul (X K A 5) (X K A 1)) (K.mul (X K A 6) (X K A 0)))))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 4: 16 S_4 S_6 ≤ 15 S_5², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small4 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 16) (K.mul (S K A 4) (S K A 6))) (K.mul (castN K 15) (K.mul (S K A 5) (S K A 5))) :=
  le_of_sub_nn K O _ _ (r2_identity4 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 736) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 4)) (dl_nn K O A hi 0 2))) (O.mul_nonneg _ _ (castN_nonneg K O 384) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 4)) (dl_nn K O A hi 0 4)))) (O.mul_nonneg _ _ (castN_nonneg K O 2016) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 448) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 3)) (dl_nn K O A hi 1 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 2240) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 2)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 896) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 2016) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 2 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 1632) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 3584) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 3 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 1856) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 4 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 4064) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 2560) (O.mul_nonneg _ _ (dl_nn K O A hi 0 1) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 304) (O.mul_nonneg _ _ (dl_nn K O A hi 0 3) (dl_nn K O A hi 0 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 2080) (O.mul_nonneg _ _ (dl_nn K O A hi 1 0) (dl_nn K O A hi 2 0)))))

theorem r2_identity5 (A : Nat → R) :
    sub K (K.mul (castN K 20) (K.mul (S K A 6) (S K A 6))) (K.mul (castN K 21) (K.mul (S K A 5) (S K A 7)))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 1904) (K.mul (K.mul (A 5) (A 5)) (dl K A 1 1))) (K.mul (castN K 112) (K.mul (K.mul (A 0) (A 5)) (dl K A 1 6)))) (K.mul (castN K 6608) (K.mul (K.mul (A 0) (A 4)) (dl K A 2 6)))) (K.mul (castN K 5120) (K.mul (K.mul (A 3) (A 3)) (dl K A 3 3)))) (K.mul (castN K 1600) (K.mul (K.mul (A 0) (A 3)) (dl K A 3 6)))) (K.mul (castN K 1344) (K.mul (K.mul (A 2) (A 2)) (dl K A 4 4)))) (K.mul (castN K 4032) (K.mul (K.mul (A 1) (A 2)) (dl K A 4 5)))) (K.mul (castN K 6464) (K.mul (K.mul (A 0) (A 2)) (dl K A 4 6)))) (K.mul (castN K 4592) (K.mul (K.mul (A 1) (A 1)) (dl K A 5 5)))) (K.mul (castN K 112) (K.mul (K.mul (A 0) (A 1)) (dl K A 5 6)))) (K.mul (castN K 3920) (K.mul (K.mul (A 0) (A 0)) (dl K A 6 6)))) (K.mul (castN K 1008) (K.mul (dl K A 1 1) (dl K A 5 5)))) (K.mul (castN K 7360) (K.mul (dl K A 1 2) (dl K A 4 5)))) (K.mul (castN K 2720) (K.mul (dl K A 1 3) (dl K A 3 5)))) (K.mul (castN K 6160) (K.mul (dl K A 1 4) (dl K A 2 5)))) (K.mul (castN K 12640) (K.mul (dl K A 2 2) (dl K A 4 4)))) (K.mul (castN K 4160) (K.mul (dl K A 2 3) (dl K A 3 4)))) (K.mul (castN K 4016) (K.mul (dl K A 2 4) (dl K A 2 4)))) := by
  rw [show S K A 5 = (K.add (K.mul (X K A 0) (X K A 5)) (K.add (K.mul (X K A 1) (X K A 4)) (K.add (K.mul (X K A 2) (X K A 3)) (K.add (K.mul (X K A 3) (X K A 2)) (K.add (K.mul (X K A 4) (X K A 1)) (K.mul (X K A 5) (X K A 0))))))) from rfl, show S K A 6 = (K.add (K.mul (X K A 0) (X K A 6)) (K.add (K.mul (X K A 1) (X K A 5)) (K.add (K.mul (X K A 2) (X K A 4)) (K.add (K.mul (X K A 3) (X K A 3)) (K.add (K.mul (X K A 4) (X K A 2)) (K.add (K.mul (X K A 5) (X K A 1)) (K.mul (X K A 6) (X K A 0)))))))) from rfl, show S K A 7 = (K.add (K.mul (X K A 0) (X K A 7)) (K.add (K.mul (X K A 1) (X K A 6)) (K.add (K.mul (X K A 2) (X K A 5)) (K.add (K.mul (X K A 3) (X K A 4)) (K.add (K.mul (X K A 4) (X K A 3)) (K.add (K.mul (X K A 5) (X K A 2)) (K.add (K.mul (X K A 6) (X K A 1)) (K.mul (X K A 7) (X K A 0))))))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 5: 21 S_5 S_7 ≤ 20 S_6², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small5 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 21) (K.mul (S K A 5) (S K A 7))) (K.mul (castN K 20) (K.mul (S K A 6) (S K A 6))) :=
  le_of_sub_nn K O _ _ (r2_identity5 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 1904) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 5) (h0 5)) (dl_nn K O A hi 0 0))) (O.mul_nonneg _ _ (castN_nonneg K O 112) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 5)) (dl_nn K O A hi 0 5)))) (O.mul_nonneg _ _ (castN_nonneg K O 6608) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 4)) (dl_nn K O A hi 1 4)))) (O.mul_nonneg _ _ (castN_nonneg K O 5120) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 2 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 1600) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 3)) (dl_nn K O A hi 2 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 1344) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 2)) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 4032) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 3 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 6464) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 3 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 4592) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 4 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 112) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 4 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 3920) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 5 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 1008) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 4 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 7360) (O.mul_nonneg _ _ (dl_nn K O A hi 0 1) (dl_nn K O A hi 3 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 2720) (O.mul_nonneg _ _ (dl_nn K O A hi 0 2) (dl_nn K O A hi 2 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 6160) (O.mul_nonneg _ _ (dl_nn K O A hi 0 3) (dl_nn K O A hi 1 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 12640) (O.mul_nonneg _ _ (dl_nn K O A hi 1 0) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 4160) (O.mul_nonneg _ _ (dl_nn K O A hi 1 1) (dl_nn K O A hi 2 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 4016) (O.mul_nonneg _ _ (dl_nn K O A hi 1 2) (dl_nn K O A hi 1 2)))))

theorem r2_identity6 (A : Nat → R) :
    sub K (K.mul (castN K 77) (K.mul (S K A 7) (S K A 7))) (K.mul (castN K 80) (K.mul (S K A 6) (S K A 8)))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 10080) (K.mul (K.mul (A 0) (A 6)) (dl K A 1 7))) (K.mul (castN K 4320) (K.mul (K.mul (A 5) (A 5)) (dl K A 2 2)))) (K.mul (castN K 12960) (K.mul (K.mul (A 3) (A 3)) (dl K A 2 6)))) (K.mul (castN K 7200) (K.mul (K.mul (A 0) (A 5)) (dl K A 2 7)))) (K.mul (castN K 18720) (K.mul (K.mul (A 3) (A 3)) (dl K A 3 5)))) (K.mul (castN K 23040) (K.mul (K.mul (A 1) (A 4)) (dl K A 3 6)))) (K.mul (castN K 20160) (K.mul (K.mul (A 3) (A 3)) (dl K A 4 4)))) (K.mul (castN K 23040) (K.mul (K.mul (A 0) (A 3)) (dl K A 4 7)))) (K.mul (castN K 12960) (K.mul (K.mul (A 2) (A 2)) (dl K A 5 5)))) (K.mul (castN K 43200) (K.mul (K.mul (A 0) (A 2)) (dl K A 5 7)))) (K.mul (castN K 14400) (K.mul (K.mul (A 1) (A 1)) (dl K A 6 6)))) (K.mul (castN K 27360) (K.mul (K.mul (A 0) (A 1)) (dl K A 6 7)))) (K.mul (castN K 10080) (K.mul (K.mul (A 0) (A 0)) (dl K A 7 7)))) (K.mul (castN K 32064) (K.mul (dl K A 1 1) (dl K A 6 6)))) (K.mul (castN K 47520) (K.mul (dl K A 1 2) (dl K A 5 6)))) (K.mul (castN K 28000) (K.mul (dl K A 1 3) (dl K A 4 6)))) (K.mul (castN K 6240) (K.mul (dl K A 1 4) (dl K A 3 6)))) (K.mul (castN K 14976) (K.mul (dl K A 1 5) (dl K A 2 6)))) (K.mul (castN K 9632) (K.mul (dl K A 1 6) (dl K A 1 6)))) (K.mul (castN K 67200) (K.mul (dl K A 2 2) (dl K A 5 5)))) (K.mul (castN K 48000) (K.mul (dl K A 2 3) (dl K A 4 5)))) (K.mul (castN K 20640) (K.mul (dl K A 2 4) (dl K A 3 5)))) (K.mul (castN K 4272) (K.mul (dl K A 2 5) (dl K A 2 5)))) (K.mul (castN K 60000) (K.mul (dl K A 3 3) (dl K A 4 4)))) (K.mul (castN K 11040) (K.mul (dl K A 3 4) (dl K A 3 4)))) := by
  rw [show S K A 6 = (K.add (K.mul (X K A 0) (X K A 6)) (K.add (K.mul (X K A 1) (X K A 5)) (K.add (K.mul (X K A 2) (X K A 4)) (K.add (K.mul (X K A 3) (X K A 3)) (K.add (K.mul (X K A 4) (X K A 2)) (K.add (K.mul (X K A 5) (X K A 1)) (K.mul (X K A 6) (X K A 0)))))))) from rfl, show S K A 7 = (K.add (K.mul (X K A 0) (X K A 7)) (K.add (K.mul (X K A 1) (X K A 6)) (K.add (K.mul (X K A 2) (X K A 5)) (K.add (K.mul (X K A 3) (X K A 4)) (K.add (K.mul (X K A 4) (X K A 3)) (K.add (K.mul (X K A 5) (X K A 2)) (K.add (K.mul (X K A 6) (X K A 1)) (K.mul (X K A 7) (X K A 0))))))))) from rfl, show S K A 8 = (K.add (K.mul (X K A 0) (X K A 8)) (K.add (K.mul (X K A 1) (X K A 7)) (K.add (K.mul (X K A 2) (X K A 6)) (K.add (K.mul (X K A 3) (X K A 5)) (K.add (K.mul (X K A 4) (X K A 4)) (K.add (K.mul (X K A 5) (X K A 3)) (K.add (K.mul (X K A 6) (X K A 2)) (K.add (K.mul (X K A 7) (X K A 1)) (K.mul (X K A 8) (X K A 0)))))))))) from rfl]
  unfold X dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- r = 2, n = 6: 80 S_6 S_8 ≤ 77 S_7², S = X ⋆ X, X_k = (k+1) A_k. -/
theorem r2_small6 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K 80) (K.mul (S K A 6) (S K A 8))) (K.mul (castN K 77) (K.mul (S K A 7) (S K A 7))) :=
  le_of_sub_nn K O _ _ (r2_identity6 K A ▸ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (castN_nonneg K O 10080) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 6)) (dl_nn K O A hi 0 6))) (O.mul_nonneg _ _ (castN_nonneg K O 4320) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 5) (h0 5)) (dl_nn K O A hi 1 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 12960) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 1 4)))) (O.mul_nonneg _ _ (castN_nonneg K O 7200) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 5)) (dl_nn K O A hi 1 5)))) (O.mul_nonneg _ _ (castN_nonneg K O 18720) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 2 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 23040) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 4)) (dl_nn K O A hi 2 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 20160) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 3) (h0 3)) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 23040) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 3)) (dl_nn K O A hi 3 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 12960) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 2) (h0 2)) (dl_nn K O A hi 4 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 43200) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 4 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 14400) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 5 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 27360) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 5 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 10080) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 6 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 32064) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 5 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 47520) (O.mul_nonneg _ _ (dl_nn K O A hi 0 1) (dl_nn K O A hi 4 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 28000) (O.mul_nonneg _ _ (dl_nn K O A hi 0 2) (dl_nn K O A hi 3 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 6240) (O.mul_nonneg _ _ (dl_nn K O A hi 0 3) (dl_nn K O A hi 2 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 14976) (O.mul_nonneg _ _ (dl_nn K O A hi 0 4) (dl_nn K O A hi 1 4)))) (O.mul_nonneg _ _ (castN_nonneg K O 9632) (O.mul_nonneg _ _ (dl_nn K O A hi 0 5) (dl_nn K O A hi 0 5)))) (O.mul_nonneg _ _ (castN_nonneg K O 67200) (O.mul_nonneg _ _ (dl_nn K O A hi 1 0) (dl_nn K O A hi 4 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 48000) (O.mul_nonneg _ _ (dl_nn K O A hi 1 1) (dl_nn K O A hi 3 1)))) (O.mul_nonneg _ _ (castN_nonneg K O 20640) (O.mul_nonneg _ _ (dl_nn K O A hi 1 2) (dl_nn K O A hi 2 2)))) (O.mul_nonneg _ _ (castN_nonneg K O 4272) (O.mul_nonneg _ _ (dl_nn K O A hi 1 3) (dl_nn K O A hi 1 3)))) (O.mul_nonneg _ _ (castN_nonneg K O 60000) (O.mul_nonneg _ _ (dl_nn K O A hi 2 0) (dl_nn K O A hi 3 0)))) (O.mul_nonneg _ _ (castN_nonneg K O 11040) (O.mul_nonneg _ _ (dl_nn K O A hi 2 1) (dl_nn K O A hi 2 1)))))

end LibSelfConvR2Small

#print axioms LibSelfConvR2Small.dl_nn
#print axioms LibSelfConvR2Small.le_of_sub_nn
#print axioms LibSelfConvR2Small.r2_identity0
#print axioms LibSelfConvR2Small.r2_small0
#print axioms LibSelfConvR2Small.r2_identity1
#print axioms LibSelfConvR2Small.r2_small1
#print axioms LibSelfConvR2Small.r2_identity2
#print axioms LibSelfConvR2Small.r2_small2
#print axioms LibSelfConvR2Small.r2_identity3
#print axioms LibSelfConvR2Small.r2_small3
#print axioms LibSelfConvR2Small.r2_identity4
#print axioms LibSelfConvR2Small.r2_small4
#print axioms LibSelfConvR2Small.r2_identity5
#print axioms LibSelfConvR2Small.r2_small5
#print axioms LibSelfConvR2Small.r2_identity6
#print axioms LibSelfConvR2Small.r2_small6

#print axioms LibSelfConvR2Small.castN_nonneg
#print axioms LibSelfConvR2Small.add_nn
