/-
  lib/Det4.lean — T46 shared library, cycle 445 (basis for G107): explicit form of the 4×4 determinant.

    det4f A        first-row expansion, four terms × Sarrus
    det_four       det 4 A = det4f A
  (Successor of Det3.det_three.)
  Lean 4 core only, no axioms.
-/
import lib.RSPsum
import lib.Det3

namespace LibDet4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDet3

variable {R : Type} (K : CRing R)

def det4f (A : Nat → Nat → R) : R :=
  K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (A 0 0)) (K.add (K.add (K.add (K.mul (K.mul (A 1 1) (A 2 2)) (A 3 3)) (K.mul (K.mul (A 1 2) (A 2 3)) (A 3 1))) (K.mul (K.mul (A 1 3) (A 2 1)) (A 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 1 3) (A 2 2)) (A 3 1)) (K.mul (K.mul (A 1 1) (A 2 3)) (A 3 2))) (K.mul (K.mul (A 1 2) (A 2 1)) (A 3 3))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (A 0 1)) (K.add (K.add (K.add (K.mul (K.mul (A 1 0) (A 2 2)) (A 3 3)) (K.mul (K.mul (A 1 2) (A 2 3)) (A 3 0))) (K.mul (K.mul (A 1 3) (A 2 0)) (A 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (A 1 3) (A 2 2)) (A 3 0)) (K.mul (K.mul (A 1 0) (A 2 3)) (A 3 2))) (K.mul (K.mul (A 1 2) (A 2 0)) (A 3 3))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (A 0 2)) (K.add (K.add (K.add (K.mul (K.mul (A 1 0) (A 2 1)) (A 3 3)) (K.mul (K.mul (A 1 1) (A 2 3)) (A 3 0))) (K.mul (K.mul (A 1 3) (A 2 0)) (A 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 1 3) (A 2 1)) (A 3 0)) (K.mul (K.mul (A 1 0) (A 2 3)) (A 3 1))) (K.mul (K.mul (A 1 1) (A 2 0)) (A 3 3))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (A 0 3)) (K.add (K.add (K.add (K.mul (K.mul (A 1 0) (A 2 1)) (A 3 2)) (K.mul (K.mul (A 1 1) (A 2 2)) (A 3 0))) (K.mul (K.mul (A 1 2) (A 2 0)) (A 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (A 1 2) (A 2 1)) (A 3 0)) (K.mul (K.mul (A 1 0) (A 2 2)) (A 3 1))) (K.mul (K.mul (A 1 1) (A 2 0)) (A 3 2))))))

theorem det_four (A : Nat → Nat → R) : det K 4 A = det4f K A := by
  show sum (toSemi K) _ (rng 4) = _
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ, sum_rng_succ, det_three, det_three, det_three, det_three]
  rfl

end LibDet4

#print axioms LibDet4.det_four
