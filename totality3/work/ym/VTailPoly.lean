/-
  ym/VTailPoly — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, sixth piece): the tail bracket of the pair with
  the boundary values in Z-powers (VTailAsm.tail_asm with VBdExp.bd_exp): for U = Z^{2M+1}, V = Z^{4M+4},
  A = cA(U, V, M), B = cB(U, V),
      tail_poly  2⁸·(2·Alt_m(h_{A,B}(a+·)) + bd) = Z^{a²}·(2·(hsum(T; 0) − (−1)^m·hsum(G; m) + Alt_m(Δ⁸G)) + 2⁸·b(a, M))
  with b(a, M) the five-term polynomial of bd_exp.
  Lean 4 core only, no axioms.
-/
import ym.VTailAsm
import ym.VBdExp

namespace VTailPoly

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- **the pair tail bracket in Z-powers** -/
theorem tail_poly (Z : R) (a M m : Nat) :
    K.mul (BooleAlt.two K 8)
        (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z (VPairTheta2.cA K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4)) M) (VPairTheta2.cB K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4))) (a + k)) m))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z M a))
        (K.mul (K.add (K.add (pwR K Z (2 * M + 1)) (pwR K Z (2 * M + 1))) (pwR K Z (2 * M + 1)))
          (VPairTheta.Ff K Z (M + 1) a)))
        (K.neg (K.mul (pwR K Z (2 * M + 1)) (VPairTheta.Ff K Z (M + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K Z (4 * M + 4)) (pwR K Z (4 * M + 4))) (VPairTheta.Ff K Z (M + 2) a))))
        (K.mul (pwR K Z (4 * M + 4)) (VPairTheta.Ff K Z (M + 2) (a + 1)))))
      = K.mul (pwR K Z (a * a))
          (K.add (K.mul (K.add K.one K.one)
              (K.add (K.add (VHead8.hsum K (VHeadPow.T K Z (VPairTheta2.cA K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4)) M) (VPairTheta2.cB K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4))) a) 0)
                  (K.neg (K.mul (AltSplit.sgn K m) (VHead8.hsum K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4)) M) (VPairTheta2.cB K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4))) a) m))))
                (K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4)) M) (VPairTheta2.cB K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4))) a) 8) m))))
            (K.mul (BooleAlt.two K 8) ((K.add (K.add (K.add (K.add
            (K.neg (K.add (K.mul (cN K M) (cN K M)) (K.neg (K.mul (cN K a) (cN K a)))))
            (K.mul (cN K 3) (K.mul (K.add (K.mul (K.add (cN K M) K.one) (K.add (cN K M) K.one))
              (K.neg (K.mul (cN K a) (cN K a)))) (pwR K Z (2 * M + 1)))))
            (K.neg (K.mul (K.add (K.mul (K.add (cN K M) K.one) (K.add (cN K M) K.one))
              (K.neg (K.mul (K.add (cN K a) K.one) (K.add (cN K a) K.one))))
              (K.mul (pwR K Z (2 * M + 1)) (pwR K Z (2 * a + 1))))))
            (K.neg (K.mul (cN K 2) (K.mul (K.add (K.mul (K.add (cN K M) (cN K 2)) (K.add (cN K M) (cN K 2)))
              (K.neg (K.mul (cN K a) (cN K a)))) (pwR K Z (4 * M + 4))))))
            (K.mul (K.add (K.mul (K.add (cN K M) (cN K 2)) (K.add (cN K M) (cN K 2)))
              (K.neg (K.mul (K.add (cN K a) K.one) (K.add (cN K a) K.one))))
              (K.mul (pwR K Z (4 * M + 4)) (pwR K Z (2 * a + 1)))))))) :=
  VTailAsm.tail_asm K Z (VPairTheta2.cA K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4)) M)
    (VPairTheta2.cB K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4))) _ _ a m (VBdExp.bd_exp K Z a M)

end VTailPoly

#print axioms VTailPoly.tail_poly
