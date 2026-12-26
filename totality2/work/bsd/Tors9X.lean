/-
  bsd/Tors9X.lean — BSD goal T39F-E1c-4 -13 (part of bsd/Tors9, the two-torsion branch of the cover, generic identities;
  split from the one-file draft, which ran past one day in one Kamiak check): phiT and x3_tors, the remainder of X3 on the diagonal is 3 s phi.
  Lean 4 core plus bsd/Tors9B. Proofs by hand.
-/
import bsd.Tors9B

namespace Tors9
open LibRing DetChain

section Gen
variable {R : Type} (K : CRing R) (x y b0 b1 b2 b3 b4 : R)

/-- phi, with X3(P, P) = 3 s phi on the curve. -/
def phiT : R := (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul ((K.mul ((K.mul ((K.mul (castZ K (1)) x)) x)) x)) x)) (K.mul ((K.mul ((K.mul (castZ K (-2)) b3)) x)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-1)) b0)) b2)) x)) x)) (K.mul ((K.mul (castZ K (-8)) b4)) x)) (K.mul ((K.mul ((K.mul (castZ K (-2)) b2)) b2)) x)) (K.mul ((K.mul (castZ K (1)) b3)) b3)) (K.mul ((K.mul ((K.mul (castZ K (1)) b0)) b2)) b3)) (K.mul ((K.mul ((K.mul (castZ K (-1)) b0)) b0)) b4)) (K.mul ((K.mul ((K.mul (castZ K (-1)) b1)) b2)) b2)) (K.mul ((K.mul (castZ K (-4)) b1)) b4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The X3 remainder on the diagonal is 3 s phi.** -/
theorem x3_tors :
    ((K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-3)) b0)) b0)) b0)) b4)) x)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (3)) b0)) b0)) b2)) b3)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-3)) b0)) b0)) b2)) b4)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-3)) b0)) b0)) b2)) x)) x)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-6)) b0)) b0)) b4)) y)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-3)) b0)) b1)) b2)) b2)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-12)) b0)) b1)) b4)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (3)) b0)) b2)) b2)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-9)) b0)) b2)) b2)) x)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (6)) b0)) b2)) b3)) y)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-6)) b0)) b2)) x)) x)) y)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (3)) b0)) b3)) b3)) x)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-6)) b0)) b3)) x)) x)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-24)) b0)) b4)) x)) x)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (3)) b0)) x)) x)) x)) x)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-3)) b1)) b2)) b2)) b2)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-6)) b1)) b2)) b2)) y)) (K.mul ((K.mul ((K.mul (castZ K (-12)) b1)) b2)) b4)) (K.mul ((K.mul ((K.mul (castZ K (-24)) b1)) b4)) y)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-6)) b2)) b2)) b2)) x)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-12)) b2)) b2)) x)) y)) (K.mul ((K.mul ((K.mul (castZ K (3)) b2)) b3)) b3)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-6)) b2)) b3)) x)) x)) (K.mul ((K.mul ((K.mul (castZ K (-24)) b2)) b4)) x)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (3)) b2)) x)) x)) x)) x)) (K.mul ((K.mul ((K.mul (castZ K (6)) b3)) b3)) y)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-12)) b3)) x)) x)) y)) (K.mul ((K.mul ((K.mul (castZ K (-48)) b4)) x)) y)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (6)) x)) x)) x)) x)) y)))
      = K.mul (castZ K 3) (K.mul (sT K x y b0 b2) (phiT K x b0 b1 b2 b3 b4)) := by
  unfold sT phiT
  lib_ring

end Gen
end Tors9

#print axioms Tors9.phiT
#print axioms Tors9.x3_tors
