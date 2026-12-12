/-
  ym/VHeadExp — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, third piece): one head term of the pair tail
  expanded into Z-powers. With A = VPairTheta2.cA(U, V, M), B = VPairTheta2.cB(U, V), U = Z^{2M+1}, V = Z^{4M+4} and
  e = 2a·r + r² (VHeadPow.T):
      T_exp   T_r = M²·Z^e − 2(M+1)²·Z^{e+2M+1} + (M+2)²·Z^{e+4M+4} − (a+r)²·(Z^e − 2·Z^{e+2M+1} + Z^{e+4M+4})
  (the six terms of work/cert/e8/hpoly.py, base exponent 2ra + r² + N).
  Lean 4 core only, no axioms.
-/
import ym.VHeadPow
import ym.VPairT
import ym.SU2CharExp

namespace VHeadExp

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- **one head term in Z-powers** -/
theorem T_exp (Z : R) (a r M : Nat) :
    VHeadPow.T K Z (VPairTheta2.cA K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4)) M)
        (VPairTheta2.cB K (pwR K Z (2 * M + 1)) (pwR K Z (4 * M + 4))) a r
      = K.add (K.add (K.add (K.mul (K.mul (cN K M) (cN K M)) (pwR K Z (2 * a * r + r * r)))
            (K.neg (K.mul (cN K 2) (K.mul (K.mul (K.add (cN K M) K.one) (K.add (cN K M) K.one))
              (K.mul (pwR K Z (2 * a * r + r * r)) (pwR K Z (2 * M + 1)))))))
            (K.mul (K.mul (K.add (cN K M) (cN K 2)) (K.add (cN K M) (cN K 2)))
              (K.mul (pwR K Z (2 * a * r + r * r)) (pwR K Z (4 * M + 4)))))
          (K.neg (K.mul (K.mul (K.add (cN K a) (cN K r)) (K.add (cN K a) (cN K r)))
            (K.add (K.add (pwR K Z (2 * a * r + r * r))
              (K.neg (K.mul (cN K 2) (K.mul (pwR K Z (2 * a * r + r * r)) (pwR K Z (2 * M + 1))))))
              (K.mul (pwR K Z (2 * a * r + r * r)) (pwR K Z (4 * M + 4)))))) := by
  unfold VHeadPow.T VPairRem.P3 VPairTheta2.cA VPairTheta2.cB
  rw [SU2CharExp.cN_mul K M M, SU2CharExp.cN_mul K (M + 1) (M + 1), SU2CharExp.cN_mul K (M + 2) (M + 2),
    SU2Char.cN_add K M 1, SU2Char.cN_add K M 2, SU2CharExp.cN_one K]
  have e2 : cN K 2 = K.add K.one K.one := by
    rw [show (2 : Nat) = 1 + 1 by rfl, SU2Char.cN_add K 1 1, SU2CharExp.cN_one K]
  rw [e2]
  generalize pwR K Z (2 * a * r + r * r) = P
  generalize pwR K Z (2 * M + 1) = u
  generalize pwR K Z (4 * M + 4) = v
  generalize cN K M = m
  generalize cN K a = A
  generalize cN K r = q
  lib_ring

end VHeadExp

#print axioms VHeadExp.T_exp
