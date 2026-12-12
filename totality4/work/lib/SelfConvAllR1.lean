/-
  lib/SelfConvAllR1.lean — T46 shared library (G1402): the second weighted self-convolution step, for every weight.

  X_k = C(k+m,m) A_k (weight r = m+1, SelfConvRw4.Xw), S = X ⋆ X (Sw). For every m, with r = m+1:
      3(2r+1) S_1 S_3 + 4r⁴(r+1) A_1²(A_1² − A_0A_2) + 2r³(r+1) A_0A_1(A_1A_2 − A_0A_3) + 4r²(r+1)³ A_0²(A_2² − A_1A_3)
        = 4(r+1) S_2²
  hence, for A_0, A_1 ≥ 0 with A_0A_2 ≤ A_1², A_0A_3 ≤ A_1A_2, A_1A_3 ≤ A_2²:   3(2m+3) S_1 S_3 ≤ 4(m+2) S_2²
  (i.e. W_2² S_1 S_3 ≤ W_1 W_3 S_2², W_n = C(n+2m+1, 2m+1)). Uses 6·C(m+3,m) = (m+1)(m+2)(m+3).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvAllR0

namespace LibSelfConvAllR1
open DetChain LibRing YMChain LibPascalLC LibSelfConvR3Small LibSelfConvRw4 LibSelfConvAllR0

variable {R : Type} (K : CRing R) (O : ORing K)

theorem C_three : ∀ m, K.mul (castN K 6) (castN K (LibBinom.C (m + 3) m))
    = K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))
        (K.add (castN K m) (K.add K.one (K.add K.one K.one)))
  | 0 => by
    show K.mul (castN K 6) (castN K 1) = K.mul (K.mul (K.add (castN K 0) K.one) (K.add (castN K 0) (K.add K.one K.one)))
        (K.add (castN K 0) (K.add K.one (K.add K.one K.one)))
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 3) (m + 1) = LibBinom.C (m + 3) m + LibBinom.C (m + 1 + 2) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 3) m) (LibBinom.C (m + 1 + 2) (m + 1))]
    have ih := C_three m
    have h2 := C_two K (m + 1)
    rw [show castN K (m + 1) = K.add K.one (castN K m) from rfl] at h2 ⊢
    rw [show K.mul (castN K 6) (K.add (castN K (LibBinom.C (m + 3) m)) (castN K (LibBinom.C (m + 1 + 2) (m + 1))))
        = K.add (K.mul (castN K 6) (castN K (LibBinom.C (m + 3) m)))
            (K.mul (castN K 3) (K.add (castN K (LibBinom.C (m + 1 + 2) (m + 1))) (castN K (LibBinom.C (m + 1 + 2) (m + 1))))) by lib_ringz,
      ih, h2]
    lib_ringz

theorem identity1 (m : Nat) (A : Nat → R) :
    K.add (K.mul (castN K (3 * (m + m + 3))) (K.mul (Sw K m A 1) (Sw K m A 3)))
      (K.add (K.mul (K.mul (castN K 4) (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one))
            (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one)) (K.add (castN K m) (K.add K.one K.one)))))
          (K.mul (K.mul (A 1) (A 1)) (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2)))))
      (K.add (K.mul (K.mul (castN K 2) (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one))
            (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))))
          (K.mul (K.mul (A 0) (A 1)) (sub K (K.mul (A 1) (A 2)) (K.mul (A 0) (A 3)))))
        (K.mul (K.mul (castN K 4) (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one))
            (K.mul (K.add (castN K m) (K.add K.one K.one)) (K.mul (K.add (castN K m) (K.add K.one K.one)) (K.add (castN K m) (K.add K.one K.one))))))
          (K.mul (K.mul (A 0) (A 0)) (sub K (K.mul (A 2) (A 2)) (K.mul (A 1) (A 3)))))))
    = K.mul (castN K (4 * (m + 2))) (K.mul (Sw K m A 2) (Sw K m A 2)) := by
  have h2 := C_two K m
  have h3 := C_three K m
  have c0 : LibBinom.C (0 + m) m = 1 := by rw [Nat.zero_add]; exact C_self m
  have c1 : LibBinom.C (1 + m) m = m + 1 := by rw [Nat.add_comm]; exact C_one m
  have c2 : LibBinom.C (2 + m) m = LibBinom.C (m + 2) m := by rw [Nat.add_comm]
  have c3 : LibBinom.C (3 + m) m = LibBinom.C (m + 3) m := by rw [Nat.add_comm]
  have q1 : castN K (m + 1) = K.add K.one (castN K m) := rfl
  have s1 : Sw K m A 1 = K.mul (K.add (K.add (castN K m) K.one) (K.add (castN K m) K.one)) (K.mul (A 0) (A 1)) := by
    show K.add (K.mul (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)))
      (K.mul (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)) (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0))) = _
    rw [c0, c1, q1]; lib_ringz
  have s2 : Sw K m A 2 = K.add (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one))) (K.mul (A 0) (A 2)))
      (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one)) (K.mul (A 1) (A 1))) := by
    show K.add (K.mul (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)))
      (K.add (K.mul (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)) (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)))
        (K.mul (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)) (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)))) = _
    rw [c0, c1, c2, q1, ← h2]
    lib_ringz
  have s3 : K.mul (castN K 3) (Sw K m A 3) = K.add (K.mul (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))
        (K.add (castN K m) (K.add K.one (K.add K.one K.one)))) (K.mul (A 0) (A 3)))
      (K.mul (K.mul (castN K 3) (K.mul (K.add (castN K m) K.one) (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one)))))
        (K.mul (A 1) (A 2))) := by
    show K.mul (castN K 3) (K.add (K.mul (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) (K.mul (castN K (LibBinom.C (3 + m) m)) (A 3)))
      (K.add (K.mul (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)) (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)))
        (K.add (K.mul (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)) (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)))
          (K.mul (K.mul (castN K (LibBinom.C (3 + m) m)) (A 3)) (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)))))) = _
    rw [c0, c1, c2, c3, q1, ← h3, ← h2]
    lib_ringz
  have L : K.mul (castN K (3 * (m + m + 3))) (K.mul (Sw K m A 1) (Sw K m A 3))
      = K.mul (K.mul (K.add (castN K m) (K.add (castN K m) (castN K 3))) (Sw K m A 1)) (K.mul (castN K 3) (Sw K m A 3)) := by
    rw [LibFrob.castN_mul K 3 (m + m + 3), LibBinom.castN_add K (m + m) 3, LibBinom.castN_add K m m]; lib_ringz
  rw [L, s3, s1, s2, LibFrob.castN_mul K 4 (m + 2), show castN K (m + 2) = K.add K.one (K.add K.one (castN K m)) from rfl]
  unfold sub
  lib_ringz

/-- every weight, n = 1: 3(2m+3) S_1 S_3 ≤ 4(m+2) S_2². -/
theorem all_r1 (m : Nat) (A : Nat → R) (h0 : O.le K.zero (A 0)) (h1 : O.le K.zero (A 1))
    (h11 : O.le (K.mul (A 0) (A 2)) (K.mul (A 1) (A 1))) (h12 : O.le (K.mul (A 0) (A 3)) (K.mul (A 1) (A 2)))
    (h22 : O.le (K.mul (A 1) (A 3)) (K.mul (A 2) (A 2))) :
    O.le (K.mul (castN K (3 * (m + m + 3))) (K.mul (Sw K m A 1) (Sw K m A 3)))
      (K.mul (castN K (4 * (m + 2))) (K.mul (Sw K m A 2) (Sw K m A 2))) := by
  rw [← identity1 K m A]
  have dd : ∀ x y : R, O.le y x → O.le K.zero (sub K x y) := fun x y h => by
    have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg y))
    exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) h2
  have cm : O.le K.zero (castN K m) := castN_nonneg K O m
  have one : O.le K.zero K.one := by
    have := castN_nonneg K O 1; exact congr_le K O rfl (by lib_ringz) this
  have p1 : O.le K.zero (K.add (castN K m) K.one) := add_nn K O _ _ cm one
  have p2 : O.le K.zero (K.add (castN K m) (K.add K.one K.one)) := add_nn K O _ _ cm (add_nn K O _ _ one one)
  have mn := fun a b (ha : O.le K.zero a) (hb : O.le K.zero b) => O.mul_nonneg a b ha hb
  have t1 := mn _ _ (mn _ _ (castN_nonneg K O 4) (mn _ _ (mn _ _ p1 p1) (mn _ _ (mn _ _ p1 p1) p2)))
    (mn _ _ (LibAmGm3Sum.sq_nn0 K O (A 1)) (dd _ _ h11))
  have t2 := mn _ _ (mn _ _ (castN_nonneg K O 2) (mn _ _ (mn _ _ p1 p1) (mn _ _ p1 p2)))
    (mn _ _ (mn _ _ h0 h1) (dd _ _ h12))
  have t3 := mn _ _ (mn _ _ (castN_nonneg K O 4) (mn _ _ (mn _ _ p1 p1) (mn _ _ p2 (mn _ _ p2 p2))))
    (mn _ _ (LibAmGm3Sum.sq_nn0 K O (A 0)) (dd _ _ h22))
  have u := O.add_le_add _ _ _ _ (O.le_refl (K.mul (castN K (3 * (m + m + 3))) (K.mul (Sw K m A 1) (Sw K m A 3))))
    (add_nn K O _ _ t1 (add_nn K O _ _ t2 t3))
  exact congr_le K O (by lib_ring) rfl u

end LibSelfConvAllR1

#print axioms LibSelfConvAllR1.C_three
#print axioms LibSelfConvAllR1.identity1
#print axioms LibSelfConvAllR1.all_r1
