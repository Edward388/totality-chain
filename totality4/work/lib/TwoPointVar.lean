/-
  lib/TwoPointVar.lean — T46 shared library: the pair-square sum of two and three points (any commutative ring).

    pairSq_two     pairSq [a, b] = (a − b)²
    pairSq_three   pairSq [a, b, c] = (a − b)² + (a − c)² + (b − c)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumVar

namespace LibTwoPointVar
open DetChain LibRing LibPsumVar

variable {R : Type} (K : CRing R)

theorem pairSq_two (a b : R) : pairSq K [a, b] = K.mul (sub K a b) (sub K a b) := by
  show K.add (K.add (K.mul (sub K a b) (sub K a b)) K.zero) (K.add K.zero K.zero) = K.mul (sub K a b) (sub K a b)
  lib_ring

theorem pairSq_three (a b c : R) : pairSq K [a, b, c] =
    K.add (K.add (K.mul (sub K a b) (sub K a b)) (K.mul (sub K a c) (sub K a c))) (K.mul (sub K b c) (sub K b c)) := by
  show K.add (K.add (K.mul (sub K a b) (sub K a b)) (K.add (K.mul (sub K a c) (sub K a c)) K.zero))
      (K.add (K.add (K.mul (sub K b c) (sub K b c)) K.zero) (K.add K.zero K.zero)) =
    K.add (K.add (K.mul (sub K a b) (sub K a b)) (K.mul (sub K a c) (sub K a c))) (K.mul (sub K b c) (sub K b c))
  lib_ring

end LibTwoPointVar

#print axioms LibTwoPointVar.pairSq_two
#print axioms LibTwoPointVar.pairSq_three
