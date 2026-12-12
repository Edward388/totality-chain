/-
  ym/VTailG — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, assembly): the pair tail bracket with the near
  head and the boundary values as the explicit polynomial gP (VH8Poly):
      tail_g   2⁸·(2·Alt_m + bd) = Z^{a²}·2·(gP(a, xo, w, y, Z) − (−1)^m·hsum(G; m) + Alt_m(Δ⁸G))
  (VTailAtom.tail_atom with VH8Poly.h8_poly; 2⁸ = 2·128).
  Lean 4 core only, no axioms.
-/
import ym.VH8Poly

namespace VTailG

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **the pair tail bracket through the explicit polynomial** -/
theorem tail_g (Z : R) (a xo m : Nat) :
    K.mul (BooleAlt.two K 8)
        (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) (a + k)) m))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z (a + xo) a))
        (K.mul (K.add (K.add (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (2 * (a + xo) + 1))) (pwR K Z (2 * (a + xo) + 1)))
          (VPairTheta.Ff K Z ((a + xo) + 1) a)))
        (K.neg (K.mul (pwR K Z (2 * (a + xo) + 1)) (VPairTheta.Ff K Z ((a + xo) + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K Z (4 * (a + xo) + 4)) (pwR K Z (4 * (a + xo) + 4))) (VPairTheta.Ff K Z ((a + xo) + 2) a))))
        (K.mul (pwR K Z (4 * (a + xo) + 4)) (VPairTheta.Ff K Z ((a + xo) + 2) (a + 1)))))
      = K.mul (pwR K Z (a * a))
          (K.mul (K.add K.one K.one)
            (K.add (K.add (VH8Poly.gP K Z a xo)
                (K.neg (K.mul (AltSplit.sgn K m) (VHead8.hsum K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) m))))
              (K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) 8) m)))) := by
  rw [VTailAtom.tail_atom K Z a xo m, ← VH8Poly.h8_poly K Z a xo]
  unfold BooleAlt.two
  generalize VTailAtom.h8A K Z a xo = h
  generalize VTailAtom.bA K Z a xo = b
  generalize K.mul (AltSplit.sgn K m) (VHead8.hsum K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) m) = f
  generalize K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) 8) m) = d
  generalize pwR K Z (a * a) = q
  rw [N0BandM.pwR_pw K (K.add K.one K.one) 8]
  unfold SU2Char.cN
  ring_z

end VTailG

#print axioms VTailG.tail_g
