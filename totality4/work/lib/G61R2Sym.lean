/-
  lib/G61R2Sym.lean — T46 shared library (G1374k, L6 glue): symmetries of the symmetrized grid coefficients.

    symQ'_swap_i, symQ'_swap_j, symQ'_swap_ij    symQ′ n i j i′ j′ is invariant under i ↔ i′, j ↔ j′, (i,i′) ↔ (j,j′)
    symU'_swap_x, symU'_swap_y                    symU′ n x y x′ y′ is invariant under x ↔ x′, y ↔ y′
    sub_sub_self''                                i ≤ N ⇒ N − (N − i) = i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Pt

namespace LibG61R2Sym
open DetChain LibRing LibG61R2Pt

variable {R : Type} (K : CRing R)

theorem symQ'_swap_i (n i j i' j' : Nat) : symQ' K n i j i' j' = symQ' K n i' j i j' := by
  unfold symQ'; lib_ring
theorem symQ'_swap_j (n i j i' j' : Nat) : symQ' K n i j i' j' = symQ' K n i j' i' j := by
  unfold symQ'; lib_ring
theorem symQ'_swap_ij (n i j i' j' : Nat) : symQ' K n i j i' j' = symQ' K n j i j' i' := by
  unfold symQ'; lib_ring
theorem symU'_swap_x (n x y x' y' : Nat) : symU' K n x y x' y' = symU' K n x' y x y' := by
  unfold symU'; lib_ring
theorem symU'_swap_y (n x y x' y' : Nat) : symU' K n x y x' y' = symU' K n x y' x' y := by
  unfold symU'; lib_ring

theorem sub_sub_self'' (N i : Nat) (h : i ≤ N) : N - (N - i) = i := LibLegInv.sub_sub_self' N i h

theorem symQ'_congr {n i j i' j' n₂ i₂ j₂ i'₂ j'₂ : Nat} (h1 : n = n₂) (h2 : i = i₂) (h3 : j = j₂) (h4 : i' = i'₂) (h5 : j' = j'₂) :
    symQ' K n i j i' j' = symQ' K n₂ i₂ j₂ i'₂ j'₂ := by
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl
theorem symU'_congr {n x y x' y' n₂ x₂ y₂ x'₂ y'₂ : Nat} (h1 : n = n₂) (h2 : x = x₂) (h3 : y = y₂) (h4 : x' = x'₂) (h5 : y' = y'₂) :
    symU' K n x y x' y' = symU' K n₂ x₂ y₂ x'₂ y'₂ := by
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl

end LibG61R2Sym

#print axioms LibG61R2Sym.symQ'_swap_i
#print axioms LibG61R2Sym.symQ'_swap_j
#print axioms LibG61R2Sym.symQ'_swap_ij
#print axioms LibG61R2Sym.symU'_swap_x
#print axioms LibG61R2Sym.symU'_swap_y
#print axioms LibG61R2Sym.sub_sub_self''
#print axioms LibG61R2Sym.symQ'_congr
#print axioms LibG61R2Sym.symU'_congr
