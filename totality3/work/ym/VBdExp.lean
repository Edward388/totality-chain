/-
  ym/VBdExp — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, fourth piece): the five boundary values bd of
  VPairT.E_T in Z-powers. With a = L+1, U = Z^{2M+1}, V = Z^{4M+4}, W = Z^{2a+1}:
      bd_exp   bd = Z^{a²}·( −(M² − a²) + 3((M+1)² − a²)·U − ((M+1)² − (a+1)²)·U·W
                             − 2((M+2)² − a²)·V + ((M+2)² − (a+1)²)·V·W )
  (the last five terms of work/cert/e8/hpoly.py).
  Lean 4 core only, no axioms.
-/
import ym.VPairT
import ym.N0BandM
import ym.SU2CharExp

namespace VBdExp

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- **the boundary values in Z-powers** -/
theorem bd_exp (Z : R) (a M : Nat) :
    K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z M a))
        (K.mul (K.add (K.add (pwR K Z (2 * M + 1)) (pwR K Z (2 * M + 1))) (pwR K Z (2 * M + 1)))
          (VPairTheta.Ff K Z (M + 1) a)))
        (K.neg (K.mul (pwR K Z (2 * M + 1)) (VPairTheta.Ff K Z (M + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K Z (4 * M + 4)) (pwR K Z (4 * M + 4))) (VPairTheta.Ff K Z (M + 2) a))))
        (K.mul (pwR K Z (4 * M + 4)) (VPairTheta.Ff K Z (M + 2) (a + 1)))
      = K.mul (pwR K Z (a * a))
          (K.add (K.add (K.add (K.add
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
              (K.mul (pwR K Z (4 * M + 4)) (pwR K Z (2 * a + 1))))) := by
  unfold VPairTheta.Ff VXL.sub
  rw [← N0BandM.pwR_pw K Z (a * a), ← N0BandM.pwR_pw K Z ((a + 1) * (a + 1))]
  rw [SU2CharExp.cN_mul K M M, SU2CharExp.cN_mul K (M + 1) (M + 1), SU2CharExp.cN_mul K (M + 2) (M + 2),
    SU2CharExp.cN_mul K a a, SU2CharExp.cN_mul K (a + 1) (a + 1),
    SU2Char.cN_add K M 1, SU2Char.cN_add K M 2, SU2Char.cN_add K a 1, SU2CharExp.cN_one K]
  rw [show (a + 1) * (a + 1) = a * a + (2 * a + 1) by lib_nat, GKS.pwR_add K Z (a * a) (2 * a + 1)]
  have e3 : cN K 3 = K.add (cN K 2) K.one := by
    rw [show (3 : Nat) = 2 + 1 by rfl, SU2Char.cN_add K 2 1, SU2CharExp.cN_one K]
  have e2 : cN K 2 = K.add K.one K.one := by
    rw [show (2 : Nat) = 1 + 1 by rfl, SU2Char.cN_add K 1 1, SU2CharExp.cN_one K]
  rw [e3, e2]
  generalize pwR K Z (a * a) = Q
  generalize pwR K Z (2 * a + 1) = W
  generalize pwR K Z (2 * M + 1) = u
  generalize pwR K Z (4 * M + 4) = v
  generalize cN K M = m
  generalize cN K a = A
  lib_ring

end VBdExp

#print axioms VBdExp.bd_exp
