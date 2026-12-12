/-
  lib/Circ2.lean — T46 shared library, cycle 434 (G101): the 2×2 circulant matrix example.

  any commutative ring, c of period 2, ζ = −1:
    lam0 / lam1    λ_0 = c_0 + c_1,  λ_1 = c_0 − c_1
    det_circ2      det Circ(c) = c_0² − c_1² = λ_0 λ_1          (the N = 2 case of CircDet.det_circ by direct computation)
  Lean 4 core only, no axioms.
-/
import lib.CompanionMin

namespace LibCirc2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDiag

variable {R : Type} (K : CRing R) (c : Nat → R)

theorem lam0 : lam K c (K.neg K.one) 2 0 = K.add (c 0) (c 1) := by
  show K.add (K.mul (c 0) K.one) (K.add (K.mul (c 1) (K.mul K.one K.one)) K.zero) = _
  lib_ring

theorem lam1 : lam K c (K.neg K.one) 2 1 = K.add (c 0) (K.neg (c 1)) := by
  show K.add (K.mul (c 0) K.one) (K.add (K.mul (c 1) (K.mul K.one (K.mul K.one (K.neg K.one)))) K.zero) = _
  lib_ring

/-- **det Circ(c) = c_0² − c_1² = λ_0 λ_1** (N = 2). -/
theorem det_circ2 (hc : ∀ m, c (m + 2) = c m) :
    det K 2 (circ c 2) = K.add (K.mul (c 0) (c 0)) (K.neg (K.mul (c 1) (c 1)))
    ∧ det K 2 (circ c 2) = K.mul (lam K c (K.neg K.one) 2 0) (lam K c (K.neg K.one) 2 1) := by
  have h2 : c 2 = c 0 := hc 0
  have h3 : c 3 = c 1 := hc 1
  have e : det K 2 (circ c 2) = K.add (K.mul (c 0) (c 0)) (K.neg (K.mul (c 1) (c 1))) := by
    rw [det_two]
    show K.add (K.mul (c (0 + (2 - 0))) (c (1 + (2 - 1)))) (K.neg (K.mul (c (1 + (2 - 0))) (c (0 + (2 - 1))))) = _
    show K.add (K.mul (c 2) (c 2)) (K.neg (K.mul (c 3) (c 1))) = _
    rw [h2, h3]
  refine ⟨e, ?_⟩
  rw [e, lam0, lam1]; lib_ring

end LibCirc2

#print axioms LibCirc2.lam0
#print axioms LibCirc2.lam1
#print axioms LibCirc2.det_circ2
