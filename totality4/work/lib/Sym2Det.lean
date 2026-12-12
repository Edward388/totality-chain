/-
  lib/Sym2Det.lean — T46 shared library, cycle 446 (G112): det Sym²A = (det A)³.

  (Expanded via Det3.det_three, then lib_ring; the central character of the symmetric-square lift GL2 → GL3 is ω².)
  Lean 4 core only, no axioms.
-/
import lib.KronDet

namespace LibSym2Det
open DetChain LibRing LibDet LibDet3 LibSym2

variable {R : Type} (K : CRing R)

/-- **det Sym²A = (det A)³.** -/
theorem det_s2 (A : Nat → Nat → R) :
    det K 3 (s2 K A) = K.mul (K.mul (det K 2 A) (det K 2 A)) (det K 2 A) := by
  rw [det_three, det_two K A]
  show K.add (K.add (K.add (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0)))) (K.mul (A 1 1) (A 1 1))) (K.mul (K.mul (K.mul (A 0 0) (A 0 1)) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1)))) (K.mul (A 1 0) (A 1 0)))) (K.mul (K.mul (K.mul (A 0 1) (A 0 1)) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0)))) (K.mul (A 1 0) (A 1 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul (A 0 1) (A 0 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0)))) (K.mul (A 1 0) (A 1 0))) (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1)))) (K.mul (A 1 0) (A 1 1)))) (K.mul (K.mul (K.mul (A 0 0) (A 0 1)) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0)))) (K.mul (A 1 1) (A 1 1))))) = K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
  lib_ring

end LibSym2Det

#print axioms LibSym2Det.det_s2
