/-
  ym/VTailAsm — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, fifth piece): the tail bracket of VPairT.E_T
  after Boole-8, with the head in Z-powers. For any boundary value bd = Z^{a²}·b:
      tail_asm  2⁸·(2·Alt_m(h_{A,B}(a+·)) + bd)
                  = Z^{a²}·(2·(hsum(T; 0) − (−1)^m·hsum(G; m) + (−1)⁸·Alt_m(Δ⁸G)) + 2⁸·b)
  (G = VPairBoole.Gq, T = VHeadPow.T; the near head hsum(T; 0) and b are the polynomial part H8 of e8b, the far head
  hsum(G; m) and Alt_m(Δ⁸G) are the e9 / VPairRem parts).
  Lean 4 core only, no axioms.
-/
import ym.VHeadPow

namespace VTailAsm

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem alg (t X Q Y b : R) (h : K.mul t X = K.mul Q Y) :
    K.mul t (K.add (K.mul (K.add K.one K.one) X) (K.mul Q b))
      = K.mul Q (K.add (K.mul (K.add K.one K.one) Y) (K.mul t b)) := by
  rw [show K.mul t (K.add (K.mul (K.add K.one K.one) X) (K.mul Q b))
      = K.add (K.mul (K.add K.one K.one) (K.mul t X)) (K.mul Q (K.mul t b)) by lib_ring, h]
  lib_ring

/-- **the tail bracket after Boole-8** -/
theorem tail_asm (Z A B bd b : R) (a m : Nat) (hb : bd = K.mul (pwR K Z (a * a)) b) :
    K.mul (BooleAlt.two K 8)
        (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z A B (a + k)) m)) bd)
      = K.mul (pwR K Z (a * a))
          (K.add (K.mul (K.add K.one K.one)
              (K.add (K.add (VHead8.hsum K (VHeadPow.T K Z A B a) 0)
                  (K.neg (K.mul (AltSplit.sgn K m) (VHead8.hsum K (VPairBoole.Gq K Z A B a) m))))
                (K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z A B a) 8) m))))
            (K.mul (BooleAlt.two K 8) b)) := by
  have key : K.mul (BooleAlt.two K 8) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z A B (a + k)) m)
      = K.mul (pwR K Z (a * a))
          (K.add (K.add (VHead8.hsum K (VHeadPow.T K Z A B a) 0)
              (K.neg (K.mul (AltSplit.sgn K m) (VHead8.hsum K (VPairBoole.Gq K Z A B a) m))))
            (K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z A B a) 8) m))) := by
    rw [VPairBoole.tail_boole K Z A B a m, VHead8.head8_eq K (VPairBoole.Gq K Z A B a) m,
      VHeadPow.hsum_pow K Z A B a 0]
  rw [hb]
  exact alg K _ _ _ _ _ key

end VTailAsm

#print axioms VTailAsm.alg
#print axioms VTailAsm.tail_asm
