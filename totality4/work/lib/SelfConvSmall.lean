/-
  lib/SelfConvSmall.lean — T46 shared library (G1359): T_n/(n+1) log-concave for n = 0, 1 (T = A ⋆ A).

  Ordered commutative ring (YMChain.ORing); A ≥ 0 with A_k A_(k+2) ≤ A_(k+1)² and A_0 A_3 ≤ A_1 A_2:
    d0_identity    3 T_1² − 4 T_0 T_2 = 8 A_0² (A_1² − A_0 A_2)
    d1_identity    8 T_2² − 9 T_1 T_3 = 12 A_0 A_1 (A_1 A_2 − A_0 A_3) + 24 A_0² (A_2² − A_1 A_3) + 8 (A_1² − A_0 A_2)²
    sc_small0      4 T_0 T_2 ≤ 3 T_1²
    sc_small1      9 T_1 T_3 ≤ 8 T_2²
  (The cases n = 0, 1 of (n+1)(n+3) T_(n+1)² ≥ (n+2)² T_n T_(n+2), agent3 T45 G61, r = 1.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCConv
import lib.PascalLC
import lib.LiggettULC1

namespace LibSelfConvSmall
open DetChain LibRing LibNewton YMChain LibLCConv LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def c3 : R := K.add K.one (K.add K.one K.one)
def c4 : R := K.add (c3 K) K.one

theorem d0_identity (A : Nat → R) :
    sub K (K.mul (c3 K) (K.mul (cv K A A 1) (cv K A A 1))) (K.mul (c4 K) (K.mul (cv K A A 0) (cv K A A 2)))
      = K.mul (K.mul (K.add (c4 K) (c4 K)) (K.mul (A 0) (A 0))) (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2))) := by
  show sub K (K.mul (c3 K) (K.mul (K.add (K.mul (A 0) (A 1)) (K.mul (A 1) (A 0))) (K.add (K.mul (A 0) (A 1)) (K.mul (A 1) (A 0)))))
      (K.mul (c4 K) (K.mul (K.mul (A 0) (A 0)) (K.add (K.mul (A 0) (A 2)) (K.add (K.mul (A 1) (A 1)) (K.mul (A 2) (A 0)))))) = _
  unfold sub c4 c3; lib_ring

theorem d1_identity (A : Nat → R) :
    sub K (K.mul (K.add (c4 K) (c4 K)) (K.mul (cv K A A 2) (cv K A A 2))) (K.mul (K.add (c4 K) (K.add (c4 K) K.one)) (K.mul (cv K A A 1) (cv K A A 3)))
      = K.add (K.add (K.mul (K.mul (K.mul (c3 K) (c4 K)) (K.mul (A 0) (A 1))) (sub K (K.mul (A 1) (A 2)) (K.mul (A 0) (A 3))))
          (K.mul (K.mul (K.mul (c3 K) (K.add (c4 K) (c4 K))) (K.mul (A 0) (A 0))) (sub K (K.mul (A 2) (A 2)) (K.mul (A 1) (A 3)))))
        (K.mul (K.add (c4 K) (c4 K)) (K.mul (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2))) (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2))))) := by
  show sub K (K.mul (K.add (c4 K) (c4 K)) (K.mul (K.add (K.mul (A 0) (A 2)) (K.add (K.mul (A 1) (A 1)) (K.mul (A 2) (A 0))))
      (K.add (K.mul (A 0) (A 2)) (K.add (K.mul (A 1) (A 1)) (K.mul (A 2) (A 0))))))
    (K.mul (K.add (c4 K) (K.add (c4 K) K.one)) (K.mul (K.add (K.mul (A 0) (A 1)) (K.mul (A 1) (A 0)))
      (K.add (K.mul (A 0) (A 3)) (K.add (K.mul (A 1) (A 2)) (K.add (K.mul (A 2) (A 1)) (K.mul (A 3) (A 0))))))) = _
  unfold sub c4 c3; lib_ring

section
variable (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k))
  (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))

theorem nn_c3 : O.le K.zero (c3 K) := by
  have o := LibLCHeat.zero_le_one K O
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ o (O.add_le_add _ _ _ _ o o))

theorem nn_c4 : O.le K.zero (c4 K) := by
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (nn_c3 K O) (LibLCHeat.zero_le_one K O))

include h0 hlc in
theorem sc_small0 : O.le (K.mul (c4 K) (K.mul (cv K A A 0) (cv K A A 2))) (K.mul (c3 K) (K.mul (cv K A A 1) (cv K A A 1))) := by
  apply le_of_sub_nonneg K O
  rw [d0_identity]
  have c := nn_c4 K O
  exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.add_le_add _ _ _ _ c c |> congr_le K O (by lib_ring) rfl) (O.mul_nonneg _ _ (h0 0) (h0 0)))
    (sub_nonneg_of_le K O _ _ (hlc 0))

include h0 hlc in
theorem sc_small1 (hsp : O.le (K.mul (A 0) (A 3)) (K.mul (A 1) (A 2))) :
    O.le (K.mul (K.add (c4 K) (K.add (c4 K) K.one)) (K.mul (cv K A A 1) (cv K A A 3)))
      (K.mul (K.add (c4 K) (c4 K)) (K.mul (cv K A A 2) (cv K A A 2))) := by
  apply le_of_sub_nonneg K O
  rw [d1_identity]
  have c3n := nn_c3 K O
  have c4n := nn_c4 K O
  have c8 : O.le K.zero (K.add (c4 K) (c4 K)) := congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ c4n c4n)
  have t1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c3n c4n) (O.mul_nonneg _ _ (h0 0) (h0 1))) (sub_nonneg_of_le K O _ _ hsp)
  have t2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c3n c8) (O.mul_nonneg _ _ (h0 0) (h0 0))) (sub_nonneg_of_le K O _ _ (hlc 1))
  have t3 := O.mul_nonneg _ _ c8 (LibLiggettULC1.sq_nonneg' K O (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2))))
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ t1 t2) t3)

end

end LibSelfConvSmall

#print axioms LibSelfConvSmall.d0_identity
#print axioms LibSelfConvSmall.d1_identity
#print axioms LibSelfConvSmall.sc_small0
#print axioms LibSelfConvSmall.sc_small1

#print axioms LibSelfConvSmall.nn_c3
#print axioms LibSelfConvSmall.nn_c4
