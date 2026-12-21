/-
  lib/KronFactor.lean — T46 shared library, cycle 448 (G113): factorization and transpose of Kronecker products.

  Pair indices (Kron), any commutative ring:
    factor     (A⊗I)(I⊗B) = A⊗B = (I⊗B)(A⊗I)      (i, k < n, j, l < m)
    ptrans     (Xᵀ)_{(i,j),(k,l)} = X_{(k,l),(i,j)}
    trans_kron (A⊗B)ᵀ = Aᵀ ⊗ Bᵀ
  Lean 4 core only, no axioms.
-/
import lib.Satake2

namespace LibKronFactor
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibKron

variable {R : Type} (K : CRing R) (n m : Nat)

theorem factor (A B : Nat → Nat → R) (i j k l : Nat) (hk : k < n) (hj : j < m) :
    pmul K n m (kron K A (ident (toSemi K))) (kron K (ident (toSemi K)) B) i j k l = kron K A B i j k l := by
  refine Eq.trans (mixed K n m A (ident (toSemi K)) (ident (toSemi K)) B i j k l) ?_
  show K.mul (mmul (toSemi K) n A (ident (toSemi K)) i k) (mmul (toSemi K) m (ident (toSemi K)) B j l) = K.mul (A i k) (B j l)
  rw [mmul_ident_r (toSemi K) n A i hk, mmul_ident_l (toSemi K) m B hj l]

theorem factor' (A B : Nat → Nat → R) (i j k l : Nat) (hi : i < n) (hl : l < m) :
    pmul K n m (kron K (ident (toSemi K)) B) (kron K A (ident (toSemi K))) i j k l = kron K A B i j k l := by
  refine Eq.trans (mixed K n m (ident (toSemi K)) B A (ident (toSemi K)) i j k l) ?_
  show K.mul (mmul (toSemi K) n (ident (toSemi K)) A i k) (mmul (toSemi K) m B (ident (toSemi K)) j l) = K.mul (A i k) (B j l)
  rw [mmul_ident_l (toSemi K) n A hi k, mmul_ident_r (toSemi K) m B j hl]

def ptrans (X : Nat → Nat → Nat → Nat → R) : Nat → Nat → Nat → Nat → R := fun i j k l => X k l i j

theorem trans_kron (A B : Nat → Nat → R) (i j k l : Nat) :
    ptrans (kron K A B) i j k l = kron K (LibMat.trans A) (LibMat.trans B) i j k l := rfl

end LibKronFactor

#print axioms LibKronFactor.factor
#print axioms LibKronFactor.factor'
#print axioms LibKronFactor.trans_kron
