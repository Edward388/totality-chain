/-
  lib/KronOne.lean — T46 shared library, cycle 458 (G126, boundary version): Kronecker product with size 1.

  Any commutative ring, pair indices (Kron):
    kron_one      (A ⊗ I₁)_{(i,0),(k,0)} = A_ik
    ptr_one       tr (A ⊗ I₁) = tr A
    ppow_one      ((A ⊗ I₁)^k)_{(i,0),(a,0)} = (A^k)_{ia}     (i, a < n)
    ptr_pow_one   tr ((A ⊗ I₁)^k) = tr A^k
  (Rankin–Selberg of GL_n × GL_1 (trivial character) = GL_n itself; boundary check of Kron.ptr_kron_pow.)
  Lean 4 core only, no axioms.
-/
import lib.TensorSatake3

namespace LibKronOne
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibKron

variable {R : Type} (K : CRing R) (n : Nat)

theorem kron_one (A : Nat → Nat → R) (i k : Nat) : kron K A (ident (toSemi K)) i 0 k 0 = A i k := by
  show K.mul (A i k) (indK (toSemi K) (decide ((0 : Nat) = 0))) = A i k
  rw [decide_eq_true rfl]; show K.mul (A i k) K.one = A i k; lib_ring

theorem ptr_one (A : Nat → Nat → R) : ptr K n 1 (kron K A (ident (toSemi K))) = trace (toSemi K) n A := by
  show sum (toSemi K) (fun i => K.add (kron K A (ident (toSemi K)) i 0 i 0) K.zero) (rng n) = sum (toSemi K) (fun i => A i i) (rng n)
  exact sum_ext (toSemi K) _ _ (fun i => by rw [kron_one]; lib_ring) _

theorem ppow_one (A : Nat → Nat → R) (k i a : Nat) (ha : a < n) :
    ppow K n 1 (kron K A (ident (toSemi K))) k i 0 a 0 = mpow (toSemi K) n A k i a := by
  rw [ppow_kron K n 1 A (ident (toSemi K)) k i 0 a 0 ha (Nat.zero_lt_succ 0)]
  show K.mul (mpow (toSemi K) n A k i a) (mpow (toSemi K) 1 (ident (toSemi K)) k 0 0) = _
  have h1 : ∀ k, mpow (toSemi K) 1 (ident (toSemi K)) k 0 0 = K.one := by
    intro k
    induction k with
    | zero => show indK (toSemi K) (decide ((0 : Nat) = 0)) = K.one; rw [decide_eq_true rfl]; rfl
    | succ k ih =>
      show K.add (K.mul (mpow (toSemi K) 1 (ident (toSemi K)) k 0 0) (indK (toSemi K) (decide ((0 : Nat) = 0)))) K.zero = K.one
      rw [ih, decide_eq_true rfl]; show K.add (K.mul K.one K.one) K.zero = K.one; lib_ring
  rw [h1]; lib_ring

theorem ptr_pow_one (A : Nat → Nat → R) (k : Nat) :
    ptr K n 1 (ppow K n 1 (kron K A (ident (toSemi K))) k) = trace (toSemi K) n (mpow (toSemi K) n A k) := by
  show sum (toSemi K) (fun i => K.add (ppow K n 1 (kron K A (ident (toSemi K))) k i 0 i 0) K.zero) (rng n)
    = sum (toSemi K) (fun i => mpow (toSemi K) n A k i i) (rng n)
  exact sum_ext_mem (toSemi K) _ _ (rng n) (fun i hi => by rw [ppow_one K n A k i i (LibBinom.mem_rng hi)]; lib_ring)

end LibKronOne

#print axioms LibKronOne.kron_one
#print axioms LibKronOne.ptr_one
#print axioms LibKronOne.ppow_one
#print axioms LibKronOne.ptr_pow_one
