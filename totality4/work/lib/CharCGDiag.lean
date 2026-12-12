/-
  lib/CharCGDiag.lean — T46 shared library, cycle 749 (G651): coefficients of A ⊗ Sym²A for diagonalizable 2×2.

    s2_dg       Sym²(dg α) = dg(α₀², α₀α₁, α₁²)   (within 3×3)
    c_cg_diag   PQ = I, PAQ = dg α ⇒ c_k(fl(A ⊗ Sym²A)) = e_k(α_i·g2(α)_j)   (any k)
  Lean 4 core only, no axioms.
-/
import lib.CharTriPow

namespace LibCharCGDiag
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibDivModOwn LibSym2

variable {R : Type} (K : CRing R)

theorem s2_dg (α : Nat → R) (j l : Nat) (hj : j < 3) (hl : l < 3) :
    s2 K (LibCircDet.dg K α) j l = LibCircDet.dg K (LibCharSymDiag.g2 K α) j l := by
  rcases three j hj with rfl | rfl | rfl <;> rcases three l hl with rfl | rfl | rfl
  · show (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.one)) = (K.mul (K.mul (α 0) (α 0)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 0) K.one) (K.mul (α 1) K.zero)) = (K.mul (K.mul (α 0) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.zero)) = (K.mul (K.mul (α 1) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.zero))) = (K.mul (K.mul (α 0) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.add (K.mul (K.mul (α 0) K.one) (K.mul (α 1) K.one)) (K.mul (K.mul (α 1) K.zero) (K.mul (α 0) K.zero))) = (K.mul (K.mul (α 0) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.one))) = (K.mul (K.mul (α 1) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.zero)) = (K.mul (K.mul (α 0) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 0) K.zero) (K.mul (α 1) K.one)) = (K.mul (K.mul (α 0) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.one)) = (K.mul (K.mul (α 1) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring

/-- **Diagonalizable 2×2: c_k(A ⊗ Sym²A) = e_k(α_i·(Sym² eigenvalues)_j).** -/
theorem c_cg_diag (k : Nat) (A P Q : LibMat.Mat R) (α : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k (3 * 2) (fl 3 (kron K A (s2 K A)))
      = LibTriCoefAll.esym K (3 * 2) k (LibRSDiag.γ K 3 α (LibCharSymDiag.g2 K α)) := by
  rw [← LibCharCGSim.c_cg_sim K k P Q A hPQ, ← LibCharKronDiag.c_cdg K k _ (LibRSDiag.γ K 3 α (LibCharSymDiag.g2 K α))]
  apply LibCharDiagz.c_ext_all; intro p q hp hq
  refine Eq.trans ?_ (LibRSDiag.fl_diag K 2 α (LibCharSymDiag.g2 K α) p q)
  have ⟨hp1, hp2⟩ := LibKronSim.rng2 1 2 p hp
  have ⟨hq1, hq2⟩ := LibKronSim.rng2 1 2 q hq
  show K.mul (LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q (dm 3 p).1 (dm 3 q).1)
      (s2 K (LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q) (dm 3 p).2 (dm 3 q).2)
    = K.mul (LibCircDet.dg K α (dm 3 p).1 (dm 3 q).1) (LibCircDet.dg K (LibCharSymDiag.g2 K α) (dm 3 p).2 (dm 3 q).2)
  rw [hD _ _ hp1 hq1, LibCharSymDiag.s2_congr_lt K _ (LibCircDet.dg K α) hD, s2_dg K α _ _ hp2 hq2]

end LibCharCGDiag

#print axioms LibCharCGDiag.s2_dg
#print axioms LibCharCGDiag.c_cg_diag
