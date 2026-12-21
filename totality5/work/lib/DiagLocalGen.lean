/-
  lib/DiagLocalGen.lean — T46 shared library, cycle 502 (G163, G164): local factor and determinant of a diagonalizable n×n Satake matrix.

  Any commutative ring, A, P, Q (n×n), PQ = I, PAQ = diag α (within range):
    euler_diag_gen   det(I − xA) = Π_{i<n}(1 − α_i x)                     (G163)
    det_conj_gen     det(PAQ) = det A
    det_diag_gen     det A = Π_{i<n} α_i                                    (G164; for the trace see TracePowSim.tr_pow_diag)
  Lean 4 core only, no axioms.
-/
import lib.PsumDiag2

namespace LibDiagLocalGen
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum

variable {R : Type} (K : CRing R) (n : Nat) (A P Q : Nat → Nat → R) (α : Nat → R)
  (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
  (hD : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = dg K α i j)

include hPQ hD in
/-- **det(I − xA) = Π(1 − α_i x).** -/
theorem euler_diag_gen (x : R) :
    det K n (imx K A x) = prodN K (fun i => K.add K.one (K.neg (K.mul (α i) x))) n := by
  rw [← LibSimInv.det_sim K n P A Q x hPQ, ← LibDiagEuler.det_I_x_diag K n α x]
  apply det_ext K n; intro i j hi hj
  show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j)))
    = K.add (idM K i j) (K.neg (K.mul x (dg K α i j)))
  rw [hD i j hi hj]

include hPQ in
theorem det_conj_gen : det K n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) = det K n A := by
  have h1 : K.mul (det K n P) (det K n Q) = K.one := by
    rw [← LibDetMul.det_mul]; exact (det_ext K n _ _ hPQ).trans (det_ident K n)
  refine Eq.trans (LibDetMul.det_mul K n (mmul (toSemi K) n P A) Q) ?_
  have e := LibDetMul.det_mul K n P A
  rw [e, show K.mul (K.mul (det K n P) (det K n A)) (det K n Q) = K.mul (det K n A) (K.mul (det K n P) (det K n Q)) by lib_ring, h1]
  lib_ring

include hPQ hD in
/-- **det A = Π α_i.** -/
theorem det_diag_gen : det K n A = prodN K α n := by
  rw [← det_conj_gen K n A P Q hPQ, det_ext K n _ (dg K α) hD, det_diag]

end LibDiagLocalGen

#print axioms LibDiagLocalGen.euler_diag_gen
#print axioms LibDiagLocalGen.det_conj_gen
#print axioms LibDiagLocalGen.det_diag_gen
