/-
  lib/KronVec.lean — T46 shared library: Kronecker products acting on doubly indexed vectors (R^n ⊗ R^n' as
  X : Nat → Nat → R), any commutative ring; no flattening of indices is needed (WeilKron does the flattening).
    kapp n n' A B X          ((A ⊗ B) X)_(i,k) = Σ_{j<n} Σ_{l<n'} A_ij B_kl X_jl
    tens x y                 (x ⊗ y)_(j,l) = x_j y_l
    kapp_tens                (A ⊗ B)(x ⊗ y) = Ax ⊗ By
    kapp_add, kapp_smul      (A ⊗ B) is linear
    kapp_ker_l, kapp_ker_r   Ax = 0 or By = 0 ⇒ (A ⊗ B)(x ⊗ y) = 0
    kapp_id                  (I ⊗ I) X = X on [0, n) × [0, n')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModFin

namespace LibKronVec
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin

variable {R : Type} (K : CRing R)

/-- ((A ⊗ B) X)_(i,k). -/
def kapp (n n' : Nat) (A B : Nat → Nat → R) (X : Nat → Nat → R) : Nat → Nat → R := fun i k =>
  sum (toSemi K) (fun j => sum (toSemi K) (fun l => K.mul (K.mul (A i j) (B k l)) (X j l)) (rng n')) (rng n)

/-- x ⊗ y. -/
def tens (x y : Nat → R) : Nat → Nat → R := fun j l => K.mul (x j) (y l)

/-- **(A ⊗ B)(x ⊗ y) = Ax ⊗ By.** -/
theorem kapp_tens (n n' : Nat) (A B : Nat → Nat → R) (x y : Nat → R) (i k : Nat) :
    kapp K n n' A B (tens K x y) i k = K.mul (mvec (toSemi K) n A x i) (mvec (toSemi K) n' B y k) := by
  show _ = K.mul (sum (toSemi K) (fun j => K.mul (A i j) (x j)) (rng n)) (sum (toSemi K) (fun l => K.mul (B k l) (y l)) (rng n'))
  refine Eq.trans ?_ (sum_mul_sum (toSemi K) (fun j => K.mul (A i j) (x j)) (fun l => K.mul (B k l) (y l)) (rng n) (rng n')).symm
  apply sum_ext (toSemi K); intro j
  apply sum_ext (toSemi K); intro l
  show K.mul (K.mul (A i j) (B k l)) (K.mul (x j) (y l)) = K.mul (K.mul (A i j) (x j)) (K.mul (B k l) (y l))
  lib_ring

theorem kapp_add (n n' : Nat) (A B : Nat → Nat → R) (X Y : Nat → Nat → R) (i k : Nat) :
    kapp K n n' A B (fun j l => K.add (X j l) (Y j l)) i k = K.add (kapp K n n' A B X i k) (kapp K n n' A B Y i k) := by
  show sum (toSemi K) _ (rng n) = K.add (sum (toSemi K) _ (rng n)) (sum (toSemi K) _ (rng n))
  refine Eq.trans ?_ (sum_add (toSemi K) _ _ (rng n))
  apply sum_ext (toSemi K); intro j
  refine Eq.trans ?_ (sum_add (toSemi K) _ _ (rng n'))
  apply sum_ext (toSemi K); intro l
  show K.mul (K.mul (A i j) (B k l)) (K.add (X j l) (Y j l))
    = K.add (K.mul (K.mul (A i j) (B k l)) (X j l)) (K.mul (K.mul (A i j) (B k l)) (Y j l))
  lib_ring

theorem kapp_smul (n n' : Nat) (A B : Nat → Nat → R) (c : R) (X : Nat → Nat → R) (i k : Nat) :
    kapp K n n' A B (fun j l => K.mul c (X j l)) i k = K.mul c (kapp K n n' A B X i k) := by
  show sum (toSemi K) _ (rng n) = K.mul c (sum (toSemi K) _ (rng n))
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ (rng n)).symm
  apply sum_ext (toSemi K); intro j
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ (rng n')).symm
  apply sum_ext (toSemi K); intro l
  show K.mul (K.mul (A i j) (B k l)) (K.mul c (X j l)) = K.mul c (K.mul (K.mul (A i j) (B k l)) (X j l))
  lib_ring

theorem kapp_ker_l (m n n' : Nat) (A B : Nat → Nat → R) (x y : Nat → R) (hx : Ker K m n A x) (i k : Nat) (hi : i < m) :
    kapp K n n' A B (tens K x y) i k = K.zero := by
  rw [kapp_tens, hx i hi]; lib_ring

theorem kapp_ker_r (m' n n' : Nat) (A B : Nat → Nat → R) (x y : Nat → R) (hy : Ker K m' n' B y) (i k : Nat) (hk : k < m') :
    kapp K n n' A B (tens K x y) i k = K.zero := by
  rw [kapp_tens, hy k hk]; lib_ring

/-- Σ_{l<n} δ_kl f(l) = f(k) for k < n. -/
theorem pick (n : Nat) (f : Nat → R) (k : Nat) (hk : k < n) :
    sum (toSemi K) (fun l => K.mul (ident (toSemi K) k l) (f l)) (rng n) = f k :=
  mmul_ident_l (toSemi K) n (fun l _ => f l) hk 0

/-- **(I ⊗ I) X = X** on [0, n) × [0, n'). -/
theorem kapp_id (n n' : Nat) (X : Nat → Nat → R) (i k : Nat) (hi : i < n) (hk : k < n') :
    kapp K n n' (ident (toSemi K)) (ident (toSemi K)) X i k = X i k := by
  show sum (toSemi K) _ (rng n) = _
  rw [sum_ext (toSemi K) _ (fun j => K.mul (ident (toSemi K) i j) (sum (toSemi K) (fun l => K.mul (ident (toSemi K) k l) (X j l)) (rng n'))) (fun j => by
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ (rng n')).symm
    apply sum_ext (toSemi K); intro l
    show K.mul (K.mul (ident (toSemi K) i j) (ident (toSemi K) k l)) (X j l)
      = K.mul (ident (toSemi K) i j) (K.mul (ident (toSemi K) k l) (X j l))
    lib_ring)]
  rw [pick K n (fun j => sum (toSemi K) (fun l => K.mul (ident (toSemi K) k l) (X j l)) (rng n')) i hi]
  exact pick K n' (fun l => X i l) k hk

end LibKronVec

#print axioms LibKronVec.kapp_tens
#print axioms LibKronVec.kapp_add
#print axioms LibKronVec.kapp_smul
#print axioms LibKronVec.kapp_ker_l
#print axioms LibKronVec.kapp_ker_r
#print axioms LibKronVec.pick
#print axioms LibKronVec.kapp_id
