/-
  lib/TriMul.lean — T46 shared library, cycle 520 (G189): products of upper triangular matrices (closure of the Borel subgroup).

  Any commutative ring, T, U n×n upper triangular (T_{ij} = 0, j < i < n):
    tri_mul_lower   (TU)_{ij} = 0  (j < i < n)
    tri_mul_diag    (TU)_{ii} = T_ii U_ii  (i < n)
  (In each term of the sum, T_{il} = 0 if l < i and U_{lj} = 0 if l > j; the diagonal via LegHasse.sum_single.)
  Lean 4 core only, no axioms.
-/
import lib.TracePow4c

namespace LibTriMul
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (n : Nat) (T U : Nat → Nat → R)
  (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < n → U i j = K.zero)

include hT hU in
theorem tri_mul_lower (i j : Nat) (hji : j < i) (hi : i < n) : mmul (toSemi K) n T U i j = K.zero := by
  show sum (toSemi K) (fun l => K.mul (T i l) (U l j)) (rng n) = K.zero
  refine (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun l hl => ?_)).trans (sum_zero (toSemi K) _)
  cases Nat.decLt l i with
  | isTrue h => show K.mul (T i l) (U l j) = K.zero; rw [hT i l h hi]; lib_ring
  | isFalse h =>
    show K.mul (T i l) (U l j) = K.zero
    rw [hU l j (Nat.lt_of_lt_of_le hji (Nat.le_of_not_lt h)) (LibBinom.mem_rng hl)]; lib_ring

include hT hU in
theorem tri_mul_diag (i : Nat) (hi : i < n) : mmul (toSemi K) n T U i i = K.mul (T i i) (U i i) := by
  show sum (toSemi K) (fun l => K.mul (T i l) (U l i)) (rng n) = _
  refine LibLegHasse.sum_single K (fun l => K.mul (T i l) (U l i)) i n hi (fun l hl hne => ?_)
  cases Nat.decLt l i with
  | isTrue h => show K.mul (T i l) (U l i) = K.zero; rw [hT i l h hi]; lib_ring
  | isFalse h =>
    show K.mul (T i l) (U l i) = K.zero
    rw [hU l i (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun e => hne e.symm)) hl]; lib_ring

end LibTriMul

#print axioms LibTriMul.tri_mul_lower
#print axioms LibTriMul.tri_mul_diag
