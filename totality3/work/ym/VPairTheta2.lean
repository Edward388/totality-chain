/-
  ym/VPairTheta2 — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e5): the theta bracket of a pair as one window sum.
      Sm_succ    S_{N+1}(f) = S_N(f) + 2·s_{N+1}·f(N+1)
      lin3       S_N(F_M) − 2U·S_N(F_{M+1}) + V·S_N(F_{M+2}) = S_N(h_{A,B}),
                 A = M² − 2U(M+1)² + V(M+2)²,  B = 1 − 2U + V   (h_{A,B} = VThetaAB.hAB, F = VPairTheta.Ff)
      theta_br   S_N(F_M) − U·S_N(F_{M+1}) − U·S_{N+1}(F_{M+1}) + V·S_{N+1}(F_{M+2})
                   = S_N(h_{A,B}) + 2·s_{N+1}·[V·F_{M+2}(N+1) − U·F_{M+1}(N+1)]
  Lean 4 core only, no axioms.
-/
import ym.VPairTheta
import ym.VThetaAB

namespace VPairTheta2

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

theorem Sm_succ (f : Nat → R) (N : Nat) :
    AltSplit.Sm K f (N + 1)
      = K.add (AltSplit.Sm K f N) (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K (N + 1)) (f (N + 1)))) := by
  show K.add (f 0) (K.mul (K.add K.one K.one)
      (K.add (QBinom.sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1))) N) (K.mul (AltSplit.sgn K (N + 1)) (f (N + 1)))))
    = K.add (K.add (f 0) (K.mul (K.add K.one K.one) (QBinom.sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1))) N)))
        (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K (N + 1)) (f (N + 1))))
  generalize QBinom.sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (f (d + 1))) N = S
  generalize K.mul (AltSplit.sgn K (N + 1)) (f (N + 1)) = t
  generalize f 0 = a
  lib_ring

/-- A = M² − 2U(M+1)² + V(M+2)² -/
def cA (U V : R) (M : Nat) : R :=
  K.add (K.add (cN K (M * M)) (K.neg (K.mul (K.add U U) (cN K ((M + 1) * (M + 1)))))) (K.mul V (cN K ((M + 2) * (M + 2))))

/-- B = 1 − 2U + V -/
def cB (U V : R) : R := K.add (K.add K.one (K.neg (K.add U U))) V

theorem lin3 (Z U V : R) (M N : Nat) :
    K.add (K.add (AltSplit.Sm K (VPairTheta.Ff K Z M) N) (K.neg (K.mul (K.add U U) (AltSplit.Sm K (VPairTheta.Ff K Z (M + 1)) N))))
        (K.mul V (AltSplit.Sm K (VPairTheta.Ff K Z (M + 2)) N))
      = AltSplit.Sm K (VThetaAB.hAB K Z (cA K U V M) (cB K U V)) N := by
  have pt : ∀ d, VThetaAB.hAB K Z (cA K U V M) (cB K U V) d
      = K.add (K.mul K.one (K.add (K.mul K.one (VPairTheta.Ff K Z M d)) (K.mul (K.neg (K.add U U)) (VPairTheta.Ff K Z (M + 1) d))))
          (K.mul V (VPairTheta.Ff K Z (M + 2) d)) := by
    intro d
    unfold VThetaAB.hAB VPairTheta.Ff VXL.sub cA cB
    rw [VXLc.pw_eq K Z (d * d), SU2CharExp.cN_mul K d d]
    generalize LinkIntegral.pwR K Z (d * d) = P
    generalize cN K d = c
    generalize cN K (M * M) = m0
    generalize cN K ((M + 1) * (M + 1)) = m1
    generalize cN K ((M + 2) * (M + 2)) = m2
    lib_ring
  rw [VThetaLo.Sm_ext K _ _ pt N,
    VThetaAB.Sm_lin K K.one V (fun d => K.add (K.mul K.one (VPairTheta.Ff K Z M d)) (K.mul (K.neg (K.add U U)) (VPairTheta.Ff K Z (M + 1) d)))
      (VPairTheta.Ff K Z (M + 2)) N,
    VThetaAB.Sm_lin K K.one (K.neg (K.add U U)) (VPairTheta.Ff K Z M) (VPairTheta.Ff K Z (M + 1)) N]
  generalize AltSplit.Sm K (VPairTheta.Ff K Z M) N = a
  generalize AltSplit.Sm K (VPairTheta.Ff K Z (M + 1)) N = b
  generalize AltSplit.Sm K (VPairTheta.Ff K Z (M + 2)) N = c
  lib_ring

/-- **theta bracket of a pair** -/
theorem theta_br (Z U V : R) (M N : Nat) :
    K.add (K.add (K.add (AltSplit.Sm K (VPairTheta.Ff K Z M) N)
        (K.neg (K.mul U (AltSplit.Sm K (VPairTheta.Ff K Z (M + 1)) N))))
        (K.neg (K.mul U (AltSplit.Sm K (VPairTheta.Ff K Z (M + 1)) (N + 1)))))
        (K.mul V (AltSplit.Sm K (VPairTheta.Ff K Z (M + 2)) (N + 1)))
      = K.add (AltSplit.Sm K (VThetaAB.hAB K Z (cA K U V M) (cB K U V)) N)
          (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K (N + 1))
            (K.add (K.mul V (VPairTheta.Ff K Z (M + 2) (N + 1))) (K.neg (K.mul U (VPairTheta.Ff K Z (M + 1) (N + 1))))))) := by
  rw [← lin3, Sm_succ K (VPairTheta.Ff K Z (M + 1)) N, Sm_succ K (VPairTheta.Ff K Z (M + 2)) N]
  generalize AltSplit.Sm K (VPairTheta.Ff K Z M) N = a
  generalize AltSplit.Sm K (VPairTheta.Ff K Z (M + 1)) N = b
  generalize AltSplit.Sm K (VPairTheta.Ff K Z (M + 2)) N = c
  generalize AltSplit.sgn K (N + 1) = s
  generalize VPairTheta.Ff K Z (M + 1) (N + 1) = x
  generalize VPairTheta.Ff K Z (M + 2) (N + 1) = y
  lib_ring

end VPairTheta2

#print axioms VPairTheta2.Sm_succ
#print axioms VPairTheta2.lin3
#print axioms VPairTheta2.theta_br
