/-
  lib/CompDiag.lean — T46 shared library, cycle 514 (G182): companion-matrix local factor, diagonalizable version.

  Any commutative ring, A, P, Q (n×n), PQ = I, PAQ = diag α:
    comp_diag3 / comp_diag4   det(I − x·comp(c(A))) = Π_{i<n}(1 − α_i x)   (n = 3, 4)
  (CompLocal.same_local + DiagLocalGen.euler_diag_gen: the characteristic coefficients alone determine the local factor of the Satake parameters.)
  Lean 4 core only, no axioms.
-/
import lib.Cayley3c

namespace LibCompDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibCompanion

variable {R : Type} (K : CRing R) (A P Q : Nat → Nat → R) (α : Nat → R) (x : R)

theorem comp_diag3
    (hPQ : ∀ i j, i < 3 → j < 3 → mmul (toSemi K) 3 P Q i j = idM K i j)
    (hD : ∀ i j, i < 3 → j < 3 → mmul (toSemi K) 3 (mmul (toSemi K) 3 P A) Q i j = dg K α i j) :
    det K 3 (imx K (comp K (LibCompLocal.cM3 K A) 2) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (α i) x))) 3 := by
  rw [← LibCompLocal.same_local3, LibDiagLocalGen.euler_diag_gen K 3 A P Q α hPQ hD]

theorem comp_diag4
    (hPQ : ∀ i j, i < 4 → j < 4 → mmul (toSemi K) 4 P Q i j = idM K i j)
    (hD : ∀ i j, i < 4 → j < 4 → mmul (toSemi K) 4 (mmul (toSemi K) 4 P A) Q i j = dg K α i j) :
    det K 4 (imx K (comp K (LibCompLocal.cM4 K A) 3) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (α i) x))) 4 := by
  rw [← LibCompLocal.same_local4, LibDiagLocalGen.euler_diag_gen K 4 A P Q α hPQ hD]

end LibCompDiag

#print axioms LibCompDiag.comp_diag3
#print axioms LibCompDiag.comp_diag4
