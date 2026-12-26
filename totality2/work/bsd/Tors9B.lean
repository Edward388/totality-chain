/-
  bsd/Tors9B.lean — BSD goal T39F-E1c-4 -13 (part of bsd/Tors9, the two-torsion branch of the cover, generic identities;
  split from the one-file draft, which ran past one day in one Kamiak check): the polynomials Fx = 3x^2 + 2 a2 x + a4 - a1 y, s = 2y + a1 x + a3 and Delta in the coefficients.
  Lean 4 core plus bsd/Z3Aff6, lib/RingTac. Proofs by hand.
-/
import bsd.Z3Aff6
import lib.RingTac

namespace Tors9
open LibRing DetChain

section Gen
variable {R : Type} (K : CRing R) (x y b0 b1 b2 b3 b4 : R)

/-- Fx = 3x^2 + 2 a2 x + a4 - a1 y. -/
def fxT : R :=
  K.add (K.add (K.add (K.mul (castZ K 3) (K.mul x x)) (K.mul (castZ K 2) (K.mul b1 x))) b3) (K.neg (K.mul b0 y))

/-- s = 2y + a1 x + a3. -/
def sT : R := K.add (K.add (K.add y y) (K.mul b0 x)) b2

/-- Delta in the coefficients. -/
def deltaT : R := (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-1)) b0)) b0)) b0)) b0)) b0)) b0)) b4)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (1)) b0)) b0)) b0)) b0)) b0)) b2)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-1)) b0)) b0)) b0)) b0)) b1)) b2)) b2)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-12)) b0)) b0)) b0)) b0)) b1)) b4)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (1)) b0)) b0)) b0)) b0)) b3)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (8)) b0)) b0)) b0)) b1)) b2)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (1)) b0)) b0)) b0)) b2)) b2)) b2)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (36)) b0)) b0)) b0)) b2)) b4)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-8)) b0)) b0)) b1)) b1)) b2)) b2)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-48)) b0)) b0)) b1)) b1)) b4)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (8)) b0)) b0)) b1)) b3)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-30)) b0)) b0)) b2)) b2)) b3)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (72)) b0)) b0)) b3)) b4)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (16)) b0)) b1)) b1)) b2)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (36)) b0)) b1)) b2)) b2)) b2)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (144)) b0)) b1)) b2)) b4)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-96)) b0)) b2)) b3)) b3)) (K.mul ((K.mul ((K.mul ((K.mul ((K.mul (castZ K (-16)) b1)) b1)) b1)) b2)) b2)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-64)) b1)) b1)) b1)) b4)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (16)) b1)) b1)) b3)) b3)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (72)) b1)) b2)) b2)) b3)) (K.mul ((K.mul ((K.mul (castZ K (288)) b1)) b3)) b4)) (K.mul ((K.mul ((K.mul ((K.mul (castZ K (-27)) b2)) b2)) b2)) b2)) (K.mul ((K.mul ((K.mul (castZ K (-216)) b2)) b2)) b4)) (K.mul ((K.mul ((K.mul (castZ K (-64)) b3)) b3)) b3)) (K.mul ((K.mul (castZ K (-432)) b4)) b4))

end Gen
end Tors9

#print axioms Tors9.fxT
#print axioms Tors9.sT
#print axioms Tors9.deltaT
