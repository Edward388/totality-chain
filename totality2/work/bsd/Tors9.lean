/-
  bsd/Tors9.lean — BSD goal T39F-E1c-4 -13 (the two-torsion branch of the cover, generic identities): over any
  commutative ring, with F the Weierstrass polynomial (bsd/Z3Aff6.wF), s = 2y + a1 x + a3 and
  Fx = 3x^2 + 2 a2 x + a4 - a1 y,
    y3_tors     2 r = -6 Fx^3 + A F + B s (bsd/Tors9Y)
    x3_tors     the remainder of X3 on the diagonal is 3 s phi (bsd/Tors9X)
    disc_tors   -64 Delta = alpha F + beta s + gamma Fx (bsd/Tors9D)
  This module only collects the three parts (one Lean file per identity).
  Lean 4 core plus bsd/Tors9Y, bsd/Tors9X, bsd/Tors9D. Proofs by hand.
-/
import bsd.Tors9Y
import bsd.Tors9X
import bsd.Tors9D

#print axioms Tors9.y3_tors
#print axioms Tors9.x3_tors
#print axioms Tors9.disc_tors
