/-
  lib/TensorCx.lean — T46 shared library: the tensor product of two cochain complexes at chain level.
  Elements of A_p ⊗ B_q are doubly indexed X : Nat → Nat → R; the two partial differentials are
    lapp n A X   = (A ⊗ 1) X,  (i, k) ↦ Σ_{j<n} A_ij X_jk
    rapp n' B X  = (1 ⊗ B) X,  (i, k) ↦ Σ_{l<n'} B_kl X_il
  and the total differential on A_p ⊗ B_q is D = d_A ⊗ 1 + (−1)^p 1 ⊗ d_B.
    lapp_tens, rapp_tens   (A ⊗ 1)(x ⊗ y) = Ax ⊗ y,  (1 ⊗ B)(x ⊗ y) = x ⊗ By
    lr_comm                (A ⊗ 1)(1 ⊗ B) = (1 ⊗ B)(A ⊗ 1)
    ll_zero, rr_zero       A'A = 0 ⇒ (A' ⊗ 1)(A ⊗ 1) = 0;  B'B = 0 ⇒ (1 ⊗ B')(1 ⊗ B) = 0
    mixed_zero             the (p+1, q+1) part of D²: s (A ⊗ 1)(1 ⊗ B) X + (−s)(1 ⊗ B)(A ⊗ 1) X = 0
    tens_cocyc_l/r         x ⊗ y with Ax = 0 (resp. By = 0) is killed by A ⊗ 1 (resp. 1 ⊗ B)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KronVec

namespace LibTensorCx
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibKronVec

variable {R : Type} (K : CRing R)

/-- (A ⊗ 1) X. -/
def lapp (n : Nat) (A : Nat → Nat → R) (X : Nat → Nat → R) : Nat → Nat → R :=
  fun i k => mvec (toSemi K) n A (fun j => X j k) i
/-- (1 ⊗ B) X. -/
def rapp (n' : Nat) (B : Nat → Nat → R) (X : Nat → Nat → R) : Nat → Nat → R :=
  fun i k => mvec (toSemi K) n' B (fun l => X i l) k

theorem lapp_tens (n : Nat) (A : Nat → Nat → R) (x y : Nat → R) (i k : Nat) :
    lapp K n A (tens K x y) i k = K.mul (mvec (toSemi K) n A x i) (y k) := by
  show sum (toSemi K) (fun j => K.mul (A i j) (K.mul (x j) (y k))) (rng n)
    = K.mul (sum (toSemi K) (fun j => K.mul (A i j) (x j)) (rng n)) (y k)
  refine Eq.trans ?_ (sum_mul (toSemi K) (y k) (fun j => K.mul (A i j) (x j)) (rng n)).symm
  apply sum_ext (toSemi K); intro j
  show K.mul (A i j) (K.mul (x j) (y k)) = K.mul (K.mul (A i j) (x j)) (y k); lib_ring

theorem rapp_tens (n' : Nat) (B : Nat → Nat → R) (x y : Nat → R) (i k : Nat) :
    rapp K n' B (tens K x y) i k = K.mul (x i) (mvec (toSemi K) n' B y k) := by
  show sum (toSemi K) (fun l => K.mul (B k l) (K.mul (x i) (y l))) (rng n')
    = K.mul (x i) (sum (toSemi K) (fun l => K.mul (B k l) (y l)) (rng n'))
  refine Eq.trans ?_ (mul_sum (toSemi K) (x i) (fun l => K.mul (B k l) (y l)) (rng n')).symm
  apply sum_ext (toSemi K); intro l
  show K.mul (B k l) (K.mul (x i) (y l)) = K.mul (x i) (K.mul (B k l) (y l)); lib_ring

/-- **(A ⊗ 1) and (1 ⊗ B) commute.** -/
theorem lr_comm (n n' : Nat) (A B : Nat → Nat → R) (X : Nat → Nat → R) (i k : Nat) :
    lapp K n A (rapp K n' B X) i k = rapp K n' B (lapp K n A X) i k := by
  show sum (toSemi K) (fun j => K.mul (A i j) (sum (toSemi K) (fun l => K.mul (B k l) (X j l)) (rng n'))) (rng n)
    = sum (toSemi K) (fun l => K.mul (B k l) (sum (toSemi K) (fun j => K.mul (A i j) (X j l)) (rng n))) (rng n')
  refine (sum_ext (toSemi K) _ (fun j => sum (toSemi K) (fun l => K.mul (A i j) (K.mul (B k l) (X j l))) (rng n'))
    (fun j => mul_sum (toSemi K) _ _ _) (rng n)).trans ?_
  refine (sum_swap (toSemi K) (fun j l => K.mul (A i j) (K.mul (B k l) (X j l))) (rng n') (rng n)).trans ?_
  refine Eq.trans ?_ (sum_ext (toSemi K) (fun l => K.mul (B k l) (sum (toSemi K) (fun j => K.mul (A i j) (X j l)) (rng n)))
    (fun l => sum (toSemi K) (fun j => K.mul (B k l) (K.mul (A i j) (X j l))) (rng n))
    (fun l => mul_sum (toSemi K) _ _ _) (rng n')).symm
  apply sum_ext (toSemi K); intro l
  apply sum_ext (toSemi K); intro j
  show K.mul (A i j) (K.mul (B k l) (X j l)) = K.mul (B k l) (K.mul (A i j) (X j l)); lib_ring

/-- **A'A = 0 ⇒ (A' ⊗ 1)(A ⊗ 1) = 0.** -/
theorem ll_zero (m n n0 : Nat) (A' A : Nat → Nat → R)
    (h : ∀ i l, i < m → l < n0 → sum (toSemi K) (fun j => K.mul (A' i j) (A j l)) (rng n) = K.zero)
    (X : Nat → Nat → R) (i k : Nat) (hi : i < m) : lapp K n A' (lapp K n0 A X) i k = K.zero :=
  comp_zero_img_ker K m n n0 A' A h _ ⟨fun j => X j k, fun _ _ => rfl⟩ i hi

/-- **B'B = 0 ⇒ (1 ⊗ B')(1 ⊗ B) = 0.** -/
theorem rr_zero (m' n' n0' : Nat) (B' B : Nat → Nat → R)
    (h : ∀ k l, k < m' → l < n0' → sum (toSemi K) (fun j => K.mul (B' k j) (B j l)) (rng n') = K.zero)
    (X : Nat → Nat → R) (i k : Nat) (hk : k < m') : rapp K n' B' (rapp K n0' B X) i k = K.zero :=
  comp_zero_img_ker K m' n' n0' B' B h _ ⟨fun l => X i l, fun _ _ => rfl⟩ k hk

/-- **The mixed part of D² vanishes**: signs s on A_p ⊗ B_q and −s on A_(p+1) ⊗ B_q. -/
theorem mixed_zero (n n' : Nat) (A B : Nat → Nat → R) (s : R) (X : Nat → Nat → R) (i k : Nat) :
    K.add (K.mul s (lapp K n A (rapp K n' B X) i k)) (K.mul (K.neg s) (rapp K n' B (lapp K n A X) i k)) = K.zero := by
  rw [lr_comm]; lib_ring

/-- x ⊗ y with x a cocycle is killed by A ⊗ 1. -/
theorem tens_cocyc_l (m n : Nat) (A : Nat → Nat → R) (x y : Nat → R) (hx : Ker K m n A x) (i k : Nat) (hi : i < m) :
    lapp K n A (tens K x y) i k = K.zero := by
  rw [lapp_tens, hx i hi]; lib_ring

/-- x ⊗ y with y a cocycle is killed by 1 ⊗ B. -/
theorem tens_cocyc_r (m' n' : Nat) (B : Nat → Nat → R) (x y : Nat → R) (hy : Ker K m' n' B y) (i k : Nat) (hk : k < m') :
    rapp K n' B (tens K x y) i k = K.zero := by
  rw [rapp_tens, hy k hk]; lib_ring

end LibTensorCx

#print axioms LibTensorCx.lapp_tens
#print axioms LibTensorCx.rapp_tens
#print axioms LibTensorCx.lr_comm
#print axioms LibTensorCx.ll_zero
#print axioms LibTensorCx.rr_zero
#print axioms LibTensorCx.mixed_zero
#print axioms LibTensorCx.tens_cocyc_l
#print axioms LibTensorCx.tens_cocyc_r
