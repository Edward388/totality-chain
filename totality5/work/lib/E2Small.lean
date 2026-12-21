/-
  lib/E2Small.lean — T46 shared library, cycle 615 (G344): closed form of e₂ (n = 2, 3, 4).

  CharQuad.e2 (recursive definition) = sum of principal 2×2 minors (same form as the x² coefficient in CharPoly34):
    e2_two, e2_three, e2_four
  Lean 4 core only, no axioms.
-/
import lib.CharQuad

namespace LibE2Small
open DetChain LibRing LibCharQuad

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem e2_two : e2 K 2 M = (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) := by
  show (K.add (K.add (K.add (K.add K.zero (K.mul (M 1 1) K.zero)) (K.neg K.zero)) (K.mul (M 0 0) (K.add (M 1 1) K.zero))) (K.neg (K.add (K.mul (M 0 1) (M 1 0)) K.zero))) = _
  lib_ring

theorem e2_three : e2 K 3 M = (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 2 2) K.zero)) (K.neg K.zero)) (K.mul (M 1 1) (K.add (M 2 2) K.zero))) (K.neg (K.add (K.mul (M 1 2) (M 2 1)) K.zero))) (K.mul (M 0 0) (K.add (M 1 1) (K.add (M 2 2) K.zero)))) (K.neg (K.add (K.mul (M 0 1) (M 1 0)) (K.add (K.mul (M 0 2) (M 2 0)) K.zero)))) = _
  lib_ring

theorem e2_four : e2 K 4 M = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2))))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 3 3) K.zero)) (K.neg K.zero)) (K.mul (M 2 2) (K.add (M 3 3) K.zero))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) K.zero))) (K.mul (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero)))) (K.neg (K.add (K.mul (M 1 2) (M 2 1)) (K.add (K.mul (M 1 3) (M 3 1)) K.zero)))) (K.mul (M 0 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero))))) (K.neg (K.add (K.mul (M 0 1) (M 1 0)) (K.add (K.mul (M 0 2) (M 2 0)) (K.add (K.mul (M 0 3) (M 3 0)) K.zero))))) = _
  lib_ring

end LibE2Small

#print axioms LibE2Small.e2_two
#print axioms LibE2Small.e2_three
#print axioms LibE2Small.e2_four
