/-
  lib/SelfConvAllR0.lean — T46 shared library (G1401): the first weighted self-convolution step, for every weight.

  X_k = C(k+m,m) A_k (weight r = m+1, SelfConvRw4.Xw), S = X ⋆ X (Sw). For every m, with p = m:
      (2p+2)² S_0 S_2 + 4(p+1)³(p+2) A_0² (A_1² − A_0A_2) = (2p+3)(p+1) S_1²
  hence, if A_0A_2 ≤ A_1²,   W_1² S_0 S_2 ≤ W_0 W_2 S_1²   with W_n = C(n+2m+1, 2m+1) (W_0 = 1, W_1 = 2m+2, W_2 = (2m+3)(m+1)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvRw4
import lib.Frob
import lib.AmGm3Sum

namespace LibSelfConvAllR0
open DetChain LibRing YMChain LibPascalLC LibSelfConvR3Small LibSelfConvRw4

variable {R : Type} (K : CRing R) (O : ORing K)

theorem C_self : ∀ n, LibBinom.C n n = 1
  | 0 => rfl
  | n + 1 => by
    show LibBinom.C n n + LibBinom.C n (n + 1 + 0) = 1
    rw [C_self n, LibBinom.C_gt n 0]

theorem C_one : ∀ m, LibBinom.C (m + 1) m = m + 1
  | 0 => rfl
  | m + 1 => by
    show LibBinom.C (m + 1) m + LibBinom.C (m + 1) (m + 1) = m + 1 + 1
    rw [C_one m, C_self (m + 1)]

theorem C_two : ∀ m, K.add (castN K (LibBinom.C (m + 2) m)) (castN K (LibBinom.C (m + 2) m))
    = K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one))
  | 0 => by
    show K.add (castN K 1) (castN K 1) = K.mul (K.add (castN K 0) K.one) (K.add (castN K 0) (K.add K.one K.one))
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 2) (m + 1) = LibBinom.C (m + 2) m + (m + 2) := by
      show LibBinom.C (m + 1 + 1) m + LibBinom.C (m + 1 + 1) (m + 1) = LibBinom.C (m + 2) m + (m + 2)
      rw [C_one (m + 1)]
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 2) m) (m + 2)]
    have q : castN K (m + 2) = K.add K.one (K.add K.one (castN K m)) := rfl
    have q1 : castN K (m + 1) = K.add K.one (castN K m) := rfl
    rw [q, q1]
    have ih := C_two m
    rw [show K.add (K.add (castN K (LibBinom.C (m + 2) m)) (K.add K.one (K.add K.one (castN K m))))
          (K.add (castN K (LibBinom.C (m + 2) m)) (K.add K.one (K.add K.one (castN K m))))
        = K.add (K.add (castN K (LibBinom.C (m + 2) m)) (castN K (LibBinom.C (m + 2) m)))
          (K.add (K.add K.one (K.add K.one (castN K m))) (K.add K.one (K.add K.one (castN K m)))) by lib_ring, ih]
    lib_ring

theorem identity0 (m : Nat) (A : Nat → R) :
    K.add (K.mul (castN K ((m + m + 2) * (m + m + 2))) (K.mul (Sw K m A 0) (Sw K m A 2)))
      (K.mul (K.mul (K.mul (castN K 4) (K.mul (K.add (castN K m) K.one) (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one))))
          (K.add (castN K m) (K.add K.one K.one)))
        (K.mul (K.mul (A 0) (A 0)) (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2)))))
    = K.mul (castN K ((m + m + 3) * (m + 1))) (K.mul (Sw K m A 1) (Sw K m A 1)) := by
  have h2 := C_two K m
  have x0 : Xw K m A 0 = K.mul (castN K (LibBinom.C (0 + m) m)) (A 0) := rfl
  have c0 : LibBinom.C (0 + m) m = 1 := by rw [Nat.zero_add]; exact C_self m
  have c1 : LibBinom.C (1 + m) m = m + 1 := by rw [Nat.add_comm]; exact C_one m
  have c2 : LibBinom.C (2 + m) m = LibBinom.C (m + 2) m := by rw [Nat.add_comm]
  have s0 : Sw K m A 0 = K.mul (A 0) (A 0) := by
    show K.mul (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) = _
    rw [c0]; lib_ringz
  have s1 : Sw K m A 1 = K.mul (K.add (K.add (castN K m) K.one) (K.add (castN K m) K.one)) (K.mul (A 0) (A 1)) := by
    show K.add (K.mul (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)))
      (K.mul (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)) (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0))) = _
    rw [c0, c1, show castN K (m + 1) = K.add K.one (castN K m) from rfl]; lib_ringz
  have s2 : Sw K m A 2 = K.add (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) (K.add K.one K.one))) (K.mul (A 0) (A 2)))
      (K.mul (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one)) (K.mul (A 1) (A 1))) := by
    show K.add (K.mul (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)) (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)))
      (K.add (K.mul (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)) (K.mul (castN K (LibBinom.C (1 + m) m)) (A 1)))
        (K.mul (K.mul (castN K (LibBinom.C (2 + m) m)) (A 2)) (K.mul (castN K (LibBinom.C (0 + m) m)) (A 0)))) = _
    rw [c0, c1, c2, show castN K (m + 1) = K.add K.one (castN K m) from rfl, ← h2]
    lib_ringz
  rw [s0, s1, s2, LibFrob.castN_mul K (m + m + 2) (m + m + 2), LibFrob.castN_mul K (m + m + 3) (m + 1),
    LibBinom.castN_add K (m + m) 2, LibBinom.castN_add K (m + m) 3, LibBinom.castN_add K m m,
    show castN K (m + 1) = K.add K.one (castN K m) from rfl]
  unfold sub
  lib_ringz

/-- every weight, n = 0: (2m+2)² S_0 S_2 ≤ (2m+3)(m+1) S_1² whenever A_0A_2 ≤ A_1². -/
theorem all_r0 (m : Nat) (A : Nat → R) (h : O.le (K.mul (A 0) (A 2)) (K.mul (A 1) (A 1))) :
    O.le (K.mul (castN K ((m + m + 2) * (m + m + 2))) (K.mul (Sw K m A 0) (Sw K m A 2)))
      (K.mul (castN K ((m + m + 3) * (m + 1))) (K.mul (Sw K m A 1) (Sw K m A 1))) := by
  rw [← identity0 K m A]
  have cm : O.le K.zero (castN K m) := castN_nonneg K O m
  have one : O.le K.zero K.one := by
    have := castN_nonneg K O 1; exact congr_le K O rfl (by lib_ringz) this
  have p1 : O.le K.zero (K.add (castN K m) K.one) := add_nn K O _ _ cm one
  have p2 : O.le K.zero (K.add (castN K m) (K.add K.one K.one)) := add_nn K O _ _ cm (add_nn K O _ _ one one)
  have c4 : O.le K.zero (castN K 4) := castN_nonneg K O 4
  have sq : O.le K.zero (K.mul (A 0) (A 0)) := LibAmGm3Sum.sq_nn0 K O (A 0)
  have d : O.le K.zero (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2))) := by
    have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.mul (A 0) (A 2))))
    exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) h2
  have t : O.le K.zero (K.mul (K.mul (K.mul (castN K 4) (K.mul (K.add (castN K m) K.one) (K.mul (K.add (castN K m) K.one) (K.add (castN K m) K.one))))
          (K.add (castN K m) (K.add K.one K.one)))
        (K.mul (K.mul (A 0) (A 0)) (sub K (K.mul (A 1) (A 1)) (K.mul (A 0) (A 2))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c4 (O.mul_nonneg _ _ p1 (O.mul_nonneg _ _ p1 p1))) p2) (O.mul_nonneg _ _ sq d)
  have u := O.add_le_add _ _ _ _ (O.le_refl (K.mul (castN K ((m + m + 2) * (m + m + 2))) (K.mul (Sw K m A 0) (Sw K m A 2)))) t
  exact congr_le K O (by lib_ring) rfl u

end LibSelfConvAllR0

#print axioms LibSelfConvAllR0.C_self
#print axioms LibSelfConvAllR0.C_one
#print axioms LibSelfConvAllR0.C_two
#print axioms LibSelfConvAllR0.identity0
#print axioms LibSelfConvAllR0.all_r0
