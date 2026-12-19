/-
  ym/VDelta5 — T45, W-pos single-ball route (W2): the fourth difference of the reversed theta sequence is a fifth
  difference of one Gaussian sequence.  With F(k) = Z^(|k − (L+1)|²):
      gr_dlt   G_j = F(j+1) − F(j)                       (VAlphaRev.Gr; by definition of CgSplit.dist)
      d4_eq    Δ⁴G_i = Δ⁵F_i                              (R2aBoole.dltK_shift)
      d5_eq    Δ⁵H_i = Σ_m (−1)^(5−m) C(5,m) H(i+m)       (any H; unfolds definitionally, ring_z)
  Lean 4 core only, no axioms.
-/
import ym.VAlphaRev
import ym.R2aBoole
import ym.R2aLin
import ym.RingZ

namespace VDelta5

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- F(k) = Z^(|k − (L+1)|²) -/
def Fd (Z : R) (L k : Nat) : R := pw K Z (CgSplit.dist k (L + 1) * CgSplit.dist k (L + 1))

theorem gr_dlt (Z : R) (L j : Nat) : VAlphaRev.Gr K Z L j = BooleAlt.dlt K (Fd K Z L) j := rfl

theorem d4_eq (Z : R) (L i : Nat) : BooleAlt.dltK K (VAlphaRev.Gr K Z L) 4 i = BooleAlt.dltK K (Fd K Z L) 5 i := by
  rw [R2aLin.dltK_congr K (VAlphaRev.Gr K Z L) (BooleAlt.dlt K (Fd K Z L)) (gr_dlt K Z L) 4 i]
  exact R2aBoole.dltK_shift K (Fd K Z L) 4 i

set_option maxRecDepth 10000 in
theorem d5_eq (G : Nat → R) (i : Nat) :
    BooleAlt.dltK K G 5 i =
      (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (cN K 1) (G i))) (K.mul (cN K 5) (G (i + 1)))) (K.neg (K.mul (cN K 10) (G (i + 2))))) (K.mul (cN K 10) (G (i + 3)))) (K.neg (K.mul (cN K 5) (G (i + 4))))) (K.mul (cN K 1) (G (i + 5)))) := by
  show (K.add (K.add (K.add (K.add (K.add (G (i + 5)) (K.neg (G (i + 4)))) (K.neg (K.add (G (i + 4)) (K.neg (G (i + 3)))))) (K.neg (K.add (K.add (G (i + 4)) (K.neg (G (i + 3)))) (K.neg (K.add (G (i + 3)) (K.neg (G (i + 2)))))))) (K.neg (K.add (K.add (K.add (G (i + 4)) (K.neg (G (i + 3)))) (K.neg (K.add (G (i + 3)) (K.neg (G (i + 2)))))) (K.neg (K.add (K.add (G (i + 3)) (K.neg (G (i + 2)))) (K.neg (K.add (G (i + 2)) (K.neg (G (i + 1)))))))))) (K.neg (K.add (K.add (K.add (K.add (G (i + 4)) (K.neg (G (i + 3)))) (K.neg (K.add (G (i + 3)) (K.neg (G (i + 2)))))) (K.neg (K.add (K.add (G (i + 3)) (K.neg (G (i + 2)))) (K.neg (K.add (G (i + 2)) (K.neg (G (i + 1)))))))) (K.neg (K.add (K.add (K.add (G (i + 3)) (K.neg (G (i + 2)))) (K.neg (K.add (G (i + 2)) (K.neg (G (i + 1)))))) (K.neg (K.add (K.add (G (i + 2)) (K.neg (G (i + 1)))) (K.neg (K.add (G (i + 1)) (K.neg (G i))))))))))) = _
  generalize G i = g0
  generalize G (i + 1) = g1
  generalize G (i + 2) = g2
  generalize G (i + 3) = g3
  generalize G (i + 4) = g4
  generalize G (i + 5) = g5
  unfold SU2Char.cN
  ring_z

end VDelta5

#print axioms VDelta5.gr_dlt
#print axioms VDelta5.d4_eq
#print axioms VDelta5.d5_eq
