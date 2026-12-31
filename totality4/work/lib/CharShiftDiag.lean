/-
  lib/CharShiftDiag.lean — T46 shared library, cycle 752 (G655): scaling and shifting of diagonalizable matrices.

    mm_smul_l/r, mm_add_l/r    linearity of matrix multiplication (entrywise)
    c_smul_diag    PQ = I, PAQ = dg α ⇒ c_k(cA) = e_k(cα)
    c_shift_diag   PQ = I, PAQ = dg α ⇒ c_k(A + cI) = e_k(α + c)   (any n, k)
  Lean 4 core only, no axioms.
-/
import lib.CharSimulDiag

namespace LibCharShiftDiag
open DetChain LibRing LibSum LibDet LibMat

variable {R : Type} (K : CRing R)

theorem mm_smul_r (n : Nat) (X Y : Nat → Nat → R) (c : R) (i j : Nat) :
    mmul (toSemi K) n X (fun a b => K.mul c (Y a b)) i j = K.mul c (mmul (toSemi K) n X Y i j) := by
  refine Eq.trans ?_ (mul_sum (toSemi K) c (fun l => K.mul (X i l) (Y l j)) (rng n)).symm
  apply sum_ext (toSemi K); intro l
  show K.mul (X i l) (K.mul c (Y l j)) = K.mul c (K.mul (X i l) (Y l j))
  generalize X i l = x; generalize Y l j = y; lib_ring

theorem mm_smul_l (n : Nat) (X Y : Nat → Nat → R) (c : R) (i j : Nat) :
    mmul (toSemi K) n (fun a b => K.mul c (X a b)) Y i j = K.mul c (mmul (toSemi K) n X Y i j) := by
  refine Eq.trans ?_ (mul_sum (toSemi K) c (fun l => K.mul (X i l) (Y l j)) (rng n)).symm
  apply sum_ext (toSemi K); intro l
  show K.mul (K.mul c (X i l)) (Y l j) = K.mul c (K.mul (X i l) (Y l j))
  generalize X i l = x; generalize Y l j = y; lib_ring

theorem mm_add_r (n : Nat) (X Y Z : Nat → Nat → R) (i j : Nat) :
    mmul (toSemi K) n X (fun a b => K.add (Y a b) (Z a b)) i j = K.add (mmul (toSemi K) n X Y i j) (mmul (toSemi K) n X Z i j) := by
  refine Eq.trans ?_ (sum_add (toSemi K) (fun l => K.mul (X i l) (Y l j)) (fun l => K.mul (X i l) (Z l j)) (rng n))
  apply sum_ext (toSemi K); intro l
  show K.mul (X i l) (K.add (Y l j) (Z l j)) = K.add (K.mul (X i l) (Y l j)) (K.mul (X i l) (Z l j))
  generalize X i l = x; generalize Y l j = y; generalize Z l j = z; lib_ring

theorem mm_add_l (n : Nat) (X Y Z : Nat → Nat → R) (i j : Nat) :
    mmul (toSemi K) n (fun a b => K.add (X a b) (Y a b)) Z i j = K.add (mmul (toSemi K) n X Z i j) (mmul (toSemi K) n Y Z i j) := by
  refine Eq.trans ?_ (sum_add (toSemi K) (fun l => K.mul (X i l) (Z l j)) (fun l => K.mul (Y i l) (Z l j)) (rng n))
  apply sum_ext (toSemi K); intro l
  show K.mul (K.add (X i l) (Y i l)) (Z l j) = K.add (K.mul (X i l) (Z l j)) (K.mul (Y i l) (Z l j))
  generalize X i l = x; generalize Y i l = y; generalize Z l j = z; lib_ring

/-- **c_k(cA) = e_k(cα).** -/
theorem c_smul_diag (n k : Nat) (A P Q : Nat → Nat → R) (α : Nat → R) (c : R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hD : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k n (fun a b => K.mul c (A a b)) = LibTriCoefAll.esym K n k (fun s => K.mul c (α s)) := by
  refine (LibCharSim.c_sim K n k P Q (fun a b => K.mul c (A a b)) hPQ).symm.trans (Eq.trans ?_ (LibCharKronDiag.c_cdg K k n (fun s => K.mul c (α s))))
  apply LibCharDiagz.c_ext_all; intro i j hi hj
  refine Eq.trans (LibAdj.mmul_congr_l K n _ (fun a b => K.mul c (mmul (toSemi K) n P A a b)) Q i j
    (fun l _ => mm_smul_r K n P A c i l)) ?_
  refine Eq.trans (mm_smul_l K n _ Q c i j) ?_
  refine (congrArg (K.mul c) (hD i j hi hj)).trans ?_
  show K.mul c (K.mul (α j) (idM K i j)) = K.mul (K.mul c (α j)) (idM K i j)
  generalize α j = a; generalize idM K i j = e; lib_ring

/-- **c_k(A + cI) = e_k(α + c).** -/
theorem c_shift_diag (n k : Nat) (A P Q : Nat → Nat → R) (α : Nat → R) (c : R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hD : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k n (fun a b => K.add (A a b) (K.mul c (idM K a b)))
      = LibTriCoefAll.esym K n k (fun s => K.add (α s) c) := by
  refine (LibCharSim.c_sim K n k P Q (fun a b => K.add (A a b) (K.mul c (idM K a b))) hPQ).symm.trans (Eq.trans ?_ (LibCharKronDiag.c_cdg K k n (fun s => K.add (α s) c)))
  apply LibCharDiagz.c_ext_all; intro i j hi hj
  refine Eq.trans (LibAdj.mmul_congr_l K n _ (fun a b => K.add (mmul (toSemi K) n P A a b) (K.mul c (P a b))) Q i j
    (fun l hl => (mm_add_r K n P A _ i l).trans (congrArg (K.add _)
      ((mm_smul_r K n P (idM K) c i l).trans (congrArg (K.mul c) (mmul_ident_r (toSemi K) n P i hl)))))) ?_
  refine (mm_add_l K n _ _ Q i j).trans ?_
  refine Eq.trans (congr (congrArg K.add (hD i j hi hj)) ((mm_smul_l K n P Q c i j).trans (congrArg (K.mul c) (hPQ i j hi hj)))) ?_
  show K.add (K.mul (α j) (idM K i j)) (K.mul c (idM K i j)) = K.mul (K.add (α j) c) (idM K i j)
  generalize α j = a; generalize idM K i j = e; lib_ring

end LibCharShiftDiag

#print axioms LibCharShiftDiag.c_smul_diag
#print axioms LibCharShiftDiag.c_shift_diag

#print axioms LibCharShiftDiag.mm_smul_r
#print axioms LibCharShiftDiag.mm_smul_l
#print axioms LibCharShiftDiag.mm_add_r
#print axioms LibCharShiftDiag.mm_add_l
