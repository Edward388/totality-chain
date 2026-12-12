/-
  lib/DiagEuler.lean — T46 shared library, cycle 482 (G144): local factor of a diagonal matrix.

  Any commutative ring, α : Nat → R:
    det_I_x_diag    det(I − x·diag(α)) = Π_{i<n} (1 − α_i x)      (CircDet.dg, det_diag, prodN)
  (Local L-factor det(1 − A X) when the Satake parameters are on the diagonal; n-fold version of EulerSum (direct sum).)
  Lean 4 core only, no axioms.
-/
import lib.KronDetGen

namespace LibDiagEuler
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum

variable {R : Type} (K : CRing R)

/-- **det(I − x diag α) = Π(1 − α_i x).** -/
theorem det_I_x_diag (n : Nat) (α : Nat → R) (x : R) :
    det K n (imx K (dg K α) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (α i) x))) n := by
  rw [← det_diag K n (fun i => K.add K.one (K.neg (K.mul (α i) x)))]
  apply det_ext K n; intro i j _ _
  show K.add (idM K i j) (K.neg (K.mul x (K.mul (α j) (idM K i j)))) = K.mul (K.add K.one (K.neg (K.mul (α j) x))) (idM K i j)
  lib_ring

end LibDiagEuler

#print axioms LibDiagEuler.det_I_x_diag
