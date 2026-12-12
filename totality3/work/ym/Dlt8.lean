/-
  ym/Dlt8 — T45, G56e-4b5 [T1] (R2a): the eighth forward difference written out,
      dlt8   Δ⁸G_i = Σ_{r ≤ 8} (−1)^{8−r} C(8, r) G_{i+r}
  (BooleAlt.dltK unfolded).  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.RingZ

namespace Dlt8

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem dlt8 (G : Nat → R) (i : Nat) :
    BooleAlt.dltK K G 8 i = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (cN K 1) (G (i))) (K.mul (K.neg (cN K 8)) (G (i + 1)))) (K.mul (cN K 28) (G (i + 1 + 1)))) (K.mul (K.neg (cN K 56)) (G (i + 1 + 1 + 1)))) (K.mul (cN K 70) (G (i + 1 + 1 + 1 + 1)))) (K.mul (K.neg (cN K 56)) (G (i + 1 + 1 + 1 + 1 + 1)))) (K.mul (cN K 28) (G (i + 1 + 1 + 1 + 1 + 1 + 1)))) (K.mul (K.neg (cN K 8)) (G (i + 1 + 1 + 1 + 1 + 1 + 1 + 1)))) (K.mul (cN K 1) (G (i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))) := by
  show BooleAlt.dlt K (BooleAlt.dlt K (BooleAlt.dlt K (BooleAlt.dlt K (BooleAlt.dlt K (BooleAlt.dlt K (BooleAlt.dlt K (BooleAlt.dlt K G))))))) i = _
  repeat unfold BooleAlt.dlt
  generalize G (i) = g0
  generalize G (i + 1) = g1
  generalize G (i + 1 + 1) = g2
  generalize G (i + 1 + 1 + 1) = g3
  generalize G (i + 1 + 1 + 1 + 1) = g4
  generalize G (i + 1 + 1 + 1 + 1 + 1) = g5
  generalize G (i + 1 + 1 + 1 + 1 + 1 + 1) = g6
  generalize G (i + 1 + 1 + 1 + 1 + 1 + 1 + 1) = g7
  generalize G (i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = g8
  unfold SU2Char.cN
  ring_z

end Dlt8

#print axioms Dlt8.dlt8
