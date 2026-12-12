/-
  lib/SelfConvAllR2.lean — T46 shared library (G1406): the third weighted self-convolution step, for every weight.

  X_k = C(k+m,m) A_k (weight r = m+1, SelfConvRw4.Xw), S = X ⋆ X (Sw). For every m:
      24(m+2) S_2 S_4 + Σ_i q_i(m) G_i = 9(2m+5) S_3²
  with six generators G_i (A_pA_q·dl, dl·dl; the same for every weight) and polynomials q_i with nonnegative integer
  coefficients (exact certificates for r = 2..17 interpolated, certs/g61_r2/allr_poly.py, gen_allr2.py), hence for A ≥ 0
  with nonnegative gapped minors 24(m+2) S_2 S_4 ≤ 9(2m+5) S_3² (W_3² S_2 S_4 ≤ W_2 W_4 S_3², W_n = C(n+2m+1, 2m+1)).
  Uses 24·C(m+4,m) = (m+1)(m+2)(m+3)(m+4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvAllR1

namespace LibSelfConvAllR2
open DetChain LibRing YMChain LibPascalLC LibSelfConvR3Small LibSelfConvRw4 LibSelfConvAllR0 LibSelfConvAllR1

variable {R : Type} (K : CRing R) (O : ORing K)

theorem C_four : ∀ m, K.mul (castN K 24) (castN K (LibBinom.C (m + 4) m))
    = K.mul (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))
        (K.add (castN K m) (K.add K.one (K.add K.one K.one)))) (K.add (castN K m) (K.add K.one (K.add K.one (K.add K.one K.one))))
  | 0 => by
    show K.mul (castN K 24) (castN K 1) = K.mul (K.mul (K.mul (K.add (castN K 0) K.one) (K.add (castN K 0) (K.add K.one K.one)))
        (K.add (castN K 0) (K.add K.one (K.add K.one K.one)))) (K.add (castN K 0) (K.add K.one (K.add K.one (K.add K.one K.one))))
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 4) (m + 1) = LibBinom.C (m + 4) m + LibBinom.C (m + 1 + 3) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 4) m) (LibBinom.C (m + 1 + 3) (m + 1))]
    have ih := C_four m
    have h3 := C_three K (m + 1)
    rw [show castN K (m + 1) = K.add K.one (castN K m) from rfl] at h3 ⊢
    rw [show K.mul (castN K 24) (K.add (castN K (LibBinom.C (m + 4) m)) (castN K (LibBinom.C (m + 1 + 3) (m + 1))))
        = K.add (K.mul (castN K 24) (castN K (LibBinom.C (m + 4) m)))
            (K.mul (castN K 4) (K.mul (castN K 6) (castN K (LibBinom.C (m + 1 + 3) (m + 1))))) by lib_ringz,
      ih, h3]
    lib_ringz

theorem identity2 (m : Nat) (A : Nat → R) :
    K.add (K.mul (castN K (24 * (m + 2))) (K.mul (Sw K m A 2) (Sw K m A 4)))
      (K.add (K.mul (K.add (castN K 96) (K.mul (castN K m) (K.add (castN K 480) (K.mul (castN K m) (K.add (castN K 1008) (K.mul (castN K m) (K.add (castN K 1152) (K.mul (castN K m) (K.add (castN K 774) (K.mul (castN K m) (K.add (castN K 306) (K.mul (castN K m) (K.add (castN K 66) (K.mul (castN K m) (castN K 6))))))))))))))) (K.mul (dl K A 1 1) (dl K A 2 2))) (K.add (K.mul (K.add (castN K 180) (K.mul (castN K m) (K.add (castN K 732) (K.mul (castN K m) (K.add (castN K 1229) (K.mul (castN K m) (K.add (castN K 1106) (K.mul (castN K m) (K.add (castN K 578) (K.mul (castN K m) (K.add (castN K 176) (K.mul (castN K m) (K.add (castN K 29) (K.mul (castN K m) (castN K 2))))))))))))))) (K.mul (K.mul (A 0) (A 0)) (dl K A 3 3))) (K.add (K.mul (K.add (castN K 96) (K.mul (castN K m) (K.add (castN K 440) (K.mul (castN K m) (K.add (castN K 832) (K.mul (castN K m) (K.add (castN K 838) (K.mul (castN K m) (K.add (castN K 484) (K.mul (castN K m) (K.add (castN K 160) (K.mul (castN K m) (K.add (castN K 28) (K.mul (castN K m) (castN K 2))))))))))))))) (K.mul (K.mul (A 0) (A 1)) (dl K A 2 3))) (K.add (K.mul (K.add (castN K 12) (K.mul (castN K m) (K.add (castN K 52) (K.mul (castN K m) (K.add (castN K 91) (K.mul (castN K m) (K.add (castN K 82) (K.mul (castN K m) (K.add (castN K 40) (K.mul (castN K m) (K.add (castN K 10) (K.mul (castN K m) (castN K 1))))))))))))) (K.mul (K.mul (A 0) (A 2)) (dl K A 1 3))) (K.add (K.mul (K.add (castN K 0) (K.mul (castN K m) (K.add (castN K 32) (K.mul (castN K m) (K.add (castN K 136) (K.mul (castN K m) (K.add (castN K 232) (K.mul (castN K m) (K.add (castN K 202) (K.mul (castN K m) (K.add (castN K 94) (K.mul (castN K m) (K.add (castN K 22) (K.mul (castN K m) (castN K 2))))))))))))))) (K.mul (K.mul (A 1) (A 1)) (dl K A 2 2))) (K.mul (K.add (castN K 36) (K.mul (castN K m) (K.add (castN K 196) (K.mul (castN K m) (K.add (castN K 449) (K.mul (castN K m) (K.add (castN K 560) (K.mul (castN K m) (K.add (castN K 410) (K.mul (castN K m) (K.add (castN K 176) (K.mul (castN K m) (K.add (castN K 41) (K.mul (castN K m) (castN K 4))))))))))))))) (K.mul (K.mul (A 1) (A 2)) (dl K A 1 2))))))))
    = K.mul (castN K (9 * (m + m + 5))) (K.mul (Sw K m A 3) (Sw K m A 3)) := by
  have h2 := C_two K m
  have h3 := C_three K m
  have h4 := C_four K m
  have c0 : LibBinom.C (0 + m) m = 1 := by rw [Nat.zero_add]; exact C_self m
  have c1 : LibBinom.C (1 + m) m = m + 1 := by rw [Nat.add_comm]; exact C_one m
  have c2 : LibBinom.C (2 + m) m = LibBinom.C (m + 2) m := by rw [Nat.add_comm]
  have c3 : LibBinom.C (3 + m) m = LibBinom.C (m + 3) m := by rw [Nat.add_comm]
  have c4 : LibBinom.C (4 + m) m = LibBinom.C (m + 4) m := by rw [Nat.add_comm]
  have q1 : castN K (m + 1) = K.add K.one (castN K m) := rfl
  have x0 : Xw K m A 0 = A 0 := by
    show K.mul (castN K (LibBinom.C (0 + m) m)) (A 0) = A 0; rw [c0]; lib_ringz
  have x1 : Xw K m A 1 = K.mul (K.add (castN K m) K.one) (A 1) := by
    show K.mul (castN K (LibBinom.C (1 + m) m)) (A 1) = _; rw [c1, q1]; lib_ringz
  have x2 : K.add (Xw K m A 2) (Xw K m A 2) = K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one))) (A 2) := by
    show K.add (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)) (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)) = _
    rw [c2, ← h2]; lib_ringz
  have x3 : K.mul (castN K 6) (Xw K m A 3) = K.mul (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))
        (K.add (castN K m) (K.add K.one (K.add K.one K.one)))) (A 3) := by
    show K.mul (castN K 6) (K.mul (castN K (LibBinom.C (3 + m) m)) (A 3)) = _
    rw [c3, ← h3]; lib_ringz
  have x4 : K.mul (castN K 24) (Xw K m A 4) = K.mul (K.mul (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))
        (K.add (castN K m) (K.add K.one (K.add K.one K.one)))) (K.add (castN K m) (K.add K.one (K.add K.one (K.add K.one K.one))))) (A 4) := by
    show K.mul (castN K 24) (K.mul (castN K (LibBinom.C (4 + m) m)) (A 4)) = _
    rw [c4, ← h4]; lib_ringz
  -- the convolutions in terms of X_0, X_1, 2X_2, 6X_3, 24X_4
  have s2 : Sw K m A 2 = K.add (K.mul (Xw K m A 0) (K.add (Xw K m A 2) (Xw K m A 2))) (K.mul (Xw K m A 1) (Xw K m A 1)) := by
    show K.add (K.mul (Xw K m A 0) (Xw K m A 2)) (K.add (K.mul (Xw K m A 1) (Xw K m A 1)) (K.mul (Xw K m A 2) (Xw K m A 0))) = _
    lib_ring
  have s3 : K.mul (castN K 3) (Sw K m A 3) = K.add (K.mul (Xw K m A 0) (K.mul (castN K 6) (Xw K m A 3)))
      (K.mul (K.mul (castN K 3) (Xw K m A 1)) (K.add (Xw K m A 2) (Xw K m A 2))) := by
    show K.mul (castN K 3) (K.add (K.mul (Xw K m A 0) (Xw K m A 3)) (K.add (K.mul (Xw K m A 1) (Xw K m A 2))
      (K.add (K.mul (Xw K m A 2) (Xw K m A 1)) (K.mul (Xw K m A 3) (Xw K m A 0))))) = _
    lib_ringz
  have s4 : K.mul (castN K 24) (Sw K m A 4) = K.add (K.mul (K.mul (castN K 2) (Xw K m A 0)) (K.mul (castN K 24) (Xw K m A 4)))
      (K.add (K.mul (K.mul (castN K 8) (Xw K m A 1)) (K.mul (castN K 6) (Xw K m A 3)))
        (K.mul (castN K 6) (K.mul (K.add (Xw K m A 2) (Xw K m A 2)) (K.add (Xw K m A 2) (Xw K m A 2))))) := by
    show K.mul (castN K 24) (K.add (K.mul (Xw K m A 0) (Xw K m A 4)) (K.add (K.mul (Xw K m A 1) (Xw K m A 3))
      (K.add (K.mul (Xw K m A 2) (Xw K m A 2)) (K.add (K.mul (Xw K m A 3) (Xw K m A 1)) (K.mul (Xw K m A 4) (Xw K m A 0)))))) = _
    lib_ringz
  have L : K.mul (castN K (24 * (m + 2))) (K.mul (Sw K m A 2) (Sw K m A 4))
      = K.mul (castN K (m + 2)) (K.mul (Sw K m A 2) (K.mul (castN K 24) (Sw K m A 4))) := by
    rw [LibFrob.castN_mul K 24 (m + 2)]; lib_ringz
  have Rr : K.mul (castN K (9 * (m + m + 5))) (K.mul (Sw K m A 3) (Sw K m A 3))
      = K.mul (castN K (m + m + 5)) (K.mul (K.mul (castN K 3) (Sw K m A 3)) (K.mul (castN K 3) (Sw K m A 3))) := by
    rw [LibFrob.castN_mul K 9 (m + m + 5)]; lib_ringz
  rw [L, Rr, s4, s3, s2, x0, x1, x2, x3, x4, LibBinom.castN_add K (m + m) 5, LibBinom.castN_add K m m,
    show castN K (m + 2) = K.add K.one (K.add K.one (castN K m)) from rfl]
  unfold dl sub
  simp only [Nat.reduceSub, Nat.reduceAdd]
  lib_ringz

/-- every weight, n = 2: 24(m+2) S_2 S_4 ≤ 9(2m+5) S_3². -/
theorem all_r2 (m : Nat) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (castN K (24 * (m + 2))) (K.mul (Sw K m A 2) (Sw K m A 4)))
      (K.mul (castN K (9 * (m + m + 5))) (K.mul (Sw K m A 3) (Sw K m A 3))) := by
  rw [← identity2 K m A]
  have cm : O.le K.zero (castN K m) := castN_nonneg K O m
  have u := O.add_le_add _ _ _ _ (O.le_refl (K.mul (castN K (24 * (m + 2))) (K.mul (Sw K m A 2) (Sw K m A 4)))) (add_nn K O _ _ (O.mul_nonneg _ _ (add_nn K O _ _ (castN_nonneg K O 96) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 480) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 1008) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 1152) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 774) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 306) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 66) (O.mul_nonneg _ _ cm (castN_nonneg K O 6))))))))))))))) (O.mul_nonneg _ _ (dl_nn K O A hi 0 0) (dl_nn K O A hi 1 0))) (add_nn K O _ _ (O.mul_nonneg _ _ (add_nn K O _ _ (castN_nonneg K O 180) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 732) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 1229) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 1106) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 578) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 176) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 29) (O.mul_nonneg _ _ cm (castN_nonneg K O 2))))))))))))))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 0)) (dl_nn K O A hi 2 0))) (add_nn K O _ _ (O.mul_nonneg _ _ (add_nn K O _ _ (castN_nonneg K O 96) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 440) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 832) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 838) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 484) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 160) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 28) (O.mul_nonneg _ _ cm (castN_nonneg K O 2))))))))))))))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 1)) (dl_nn K O A hi 1 1))) (add_nn K O _ _ (O.mul_nonneg _ _ (add_nn K O _ _ (castN_nonneg K O 12) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 52) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 91) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 82) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 40) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 10) (O.mul_nonneg _ _ cm (castN_nonneg K O 1))))))))))))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 0) (h0 2)) (dl_nn K O A hi 0 2))) (add_nn K O _ _ (O.mul_nonneg _ _ (add_nn K O _ _ (castN_nonneg K O 0) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 32) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 136) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 232) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 202) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 94) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 22) (O.mul_nonneg _ _ cm (castN_nonneg K O 2))))))))))))))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 1)) (dl_nn K O A hi 1 0))) (O.mul_nonneg _ _ (add_nn K O _ _ (castN_nonneg K O 36) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 196) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 449) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 560) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 410) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 176) (O.mul_nonneg _ _ cm (add_nn K O _ _ (castN_nonneg K O 41) (O.mul_nonneg _ _ cm (castN_nonneg K O 4))))))))))))))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 1) (h0 2)) (dl_nn K O A hi 0 1))))))))
  exact congr_le K O (by lib_ring) rfl u

end LibSelfConvAllR2

#print axioms LibSelfConvAllR2.C_four
#print axioms LibSelfConvAllR2.identity2
#print axioms LibSelfConvAllR2.all_r2
