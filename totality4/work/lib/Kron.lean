/-
  lib/Kron.lean — T46 shared library, cycle 439 (G104, G105): Kronecker product with pair indices.

  Any commutative ring. Pair-indexed matrix X (i, j) (k, l)  (row (i,j), column (k,l), i,k < n, j,l < m):
    kron A B        (A⊗B)_{(i,j),(k,l)} = A_ik B_jl
    pmul X Y        Σ_{a<n} Σ_{b<m} X_{(i,j),(a,b)} Y_{(a,b),(k,l)}
    mixed           (A⊗B)(C⊗D) = AC ⊗ BD                              (G104)
    ppow, ptr       pair-indexed power, trace
    ppow_kron       (A⊗B)^k = A^k ⊗ B^k   (within the index range)
    ptr_kron        tr(A⊗B) = tr A · tr B
    ptr_kron_pow    tr((A⊗B)^k) = tr(A^k) · tr(B^k)                    (G105; basis of the Rankin–Selberg local factor)
  Lean 4 core only, no axioms.
-/
import lib.RevChar

namespace LibKron
open DetChain LibRing LibSum LibSemi LibMat LibLegSum

variable {R : Type} (K : CRing R) (n m : Nat)

def kron (A B : Nat → Nat → R) : Nat → Nat → Nat → Nat → R := fun i j k l => K.mul (A i k) (B j l)

def pmul (X Y : Nat → Nat → Nat → Nat → R) : Nat → Nat → Nat → Nat → R := fun i j k l =>
  sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (X i j a b) (Y a b k l)) (rng m)) (rng n)

/-- **(A⊗B)(C⊗D) = AC ⊗ BD.** -/
theorem mixed (A B C D : Nat → Nat → R) (i j k l : Nat) :
    pmul K n m (kron K A B) (kron K C D) i j k l = kron K (mmul (toSemi K) n A C) (mmul (toSemi K) m B D) i j k l := by
  show _ = K.mul (sum (toSemi K) (fun a => K.mul (A i a) (C a k)) (rng n)) (sum (toSemi K) (fun b => K.mul (B j b) (D b l)) (rng m))
  refine Eq.trans ?_ (sum_mul_sum (toSemi K) (fun a => K.mul (A i a) (C a k)) (fun b => K.mul (B j b) (D b l)) (rng n) (rng m)).symm
  exact sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => by
    show K.mul (K.mul (A i a) (B j b)) (K.mul (C a k) (D b l)) = K.mul (K.mul (A i a) (C a k)) (K.mul (B j b) (D b l)); lib_ring) _) _

def ppow (X : Nat → Nat → Nat → Nat → R) : Nat → Nat → Nat → Nat → Nat → R
  | 0 => kron K (ident (toSemi K)) (ident (toSemi K))
  | k + 1 => pmul K n m (ppow X k) X

def ptr (X : Nat → Nat → Nat → Nat → R) : R :=
  sum (toSemi K) (fun i => sum (toSemi K) (fun j => X i j i j) (rng m)) (rng n)

theorem pmul_congr_l (X X' Y : Nat → Nat → Nat → Nat → R) (i j k l : Nat)
    (h : ∀ a b, a < n → b < m → X i j a b = X' i j a b) : pmul K n m X Y i j k l = pmul K n m X' Y i j k l :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun a ha => sum_ext_mem (toSemi K) _ _ (rng m) (fun b hb => by
    show K.mul (X i j a b) _ = K.mul (X' i j a b) _
    rw [h a b (LibBinom.mem_rng ha) (LibBinom.mem_rng hb)]))

/-- **(A⊗B)^k = A^k ⊗ B^k.** -/
theorem ppow_kron (A B : Nat → Nat → R) : ∀ k i j a b, a < n → b < m →
    ppow K n m (kron K A B) k i j a b = kron K (mpow (toSemi K) n A k) (mpow (toSemi K) m B k) i j a b
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, i, j, a, b, _, _ => by
    show pmul K n m (ppow K n m (kron K A B) k) (kron K A B) i j a b = _
    rw [pmul_congr_l K n m _ (kron K (mpow (toSemi K) n A k) (mpow (toSemi K) m B k)) _ i j a b
      (fun a' b' ha hb => ppow_kron A B k i j a' b' ha hb)]
    exact mixed K n m _ _ A B i j a b

theorem ptr_kron (A B : Nat → Nat → R) :
    ptr K n m (kron K A B) = K.mul (trace (toSemi K) n A) (trace (toSemi K) m B) := by
  show _ = K.mul (sum (toSemi K) (fun i => A i i) (rng n)) (sum (toSemi K) (fun j => B j j) (rng m))
  exact (sum_mul_sum (toSemi K) (fun i => A i i) (fun j => B j j) (rng n) (rng m)).symm

/-- **tr((A⊗B)^k) = tr(A^k)·tr(B^k).** -/
theorem ptr_kron_pow (A B : Nat → Nat → R) (k : Nat) :
    ptr K n m (ppow K n m (kron K A B) k)
      = K.mul (trace (toSemi K) n (mpow (toSemi K) n A k)) (trace (toSemi K) m (mpow (toSemi K) m B k)) := by
  refine Eq.trans ?_ (ptr_kron K n m (mpow (toSemi K) n A k) (mpow (toSemi K) m B k))
  exact sum_ext_mem (toSemi K) _ _ (rng n) (fun i hi => sum_ext_mem (toSemi K) _ _ (rng m) (fun j hj =>
    ppow_kron K n m A B k i j i j (LibBinom.mem_rng hi) (LibBinom.mem_rng hj)))

end LibKron

#print axioms LibKron.mixed
#print axioms LibKron.ppow_kron
#print axioms LibKron.ptr_kron
#print axioms LibKron.ptr_kron_pow

#print axioms LibKron.pmul_congr_l
