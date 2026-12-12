/-
  lib/Det5.lean — T46 shared library, cycle 579 (G291): first-row expansion of the 5×5 determinant.

    det5f A        Σ_{j<5} (−1)ʲ A₀ⱼ · det4f (minor A j)      (each minor via Det4.det4f)
    det_five       det 5 A = det5f A
  (next after Det4.det_four; for Sym⁴ (5×5) local factors.)
  Lean 4 core only, no axioms.
-/
import lib.SatakeSym

namespace LibDet5
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDet4

variable {R : Type} (K : CRing R)

def det5f (A : Nat → Nat → R) : R :=
  K.add (K.add (K.add (K.add (K.add K.zero
    (K.mul (K.mul (sg K 0) (A 0 0)) (det4f K (minor A 0))))
    (K.mul (K.mul (sg K 1) (A 0 1)) (det4f K (minor A 1))))
    (K.mul (K.mul (sg K 2) (A 0 2)) (det4f K (minor A 2))))
    (K.mul (K.mul (sg K 3) (A 0 3)) (det4f K (minor A 3))))
    (K.mul (K.mul (sg K 4) (A 0 4)) (det4f K (minor A 4)))

theorem det_five (A : Nat → Nat → R) : det K 5 A = det5f K A := by
  show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K 4 (minor A j))) (rng 5) = _
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ, sum_rng_succ, sum_rng_succ, det_four, det_four, det_four, det_four, det_four]
  rfl

end LibDet5

#print axioms LibDet5.det_five
