/-
  ym/VPairT — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e8′ link): the pair E = theta part + finite tail.
  From VPairFin.E_fin and VThetaSplit.Sm_split (s_L·s_{L+1} = −1), for every n:
      E_T   E(α_L, A_L(0), α_{L+1}, A_{L+1}(0), U, V; M)
              = s_L·S_{L+1+n}(G) + [2·Alt_{n+1}(k ↦ G(L+1+k)) + bd]
  with G = h_{A,B} (VThetaAB.hAB, A = VPairTheta2.cA, B = VPairTheta2.cB) and bd the five boundary values of E_fin.
  For even L the first part is ≥ −ε (VThetaAB.theta_eps_AB with N = L+1+n); the bracket is the tail part T.
  Lean 4 core only, no axioms.
-/
import ym.VPairFin

namespace VPairT

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

/-- s_L·S_L(f) = s_L·S_{L+1+n}(f) + 2·Alt_{n+1}(f(L+1+·)) -/
theorem sm_shift (f : Nat → R) (L n : Nat) :
    K.mul (AltSplit.sgn K L) (AltSplit.Sm K f L)
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K f (L + 1 + n)))
          (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1))) := by
  rw [VThetaSplit.Sm_split K f L n, AltSplit.sgn_succ]
  have e := AltSplit.sgn_sq K L
  have r : K.mul (AltSplit.sgn K L) (K.add (AltSplit.Sm K f L)
        (K.mul (K.add K.one K.one) (K.mul (K.neg (AltSplit.sgn K L)) (BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1)))))
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K f L))
          (K.neg (K.mul (K.mul (AltSplit.sgn K L) (AltSplit.sgn K L))
            (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1))))) := by
    generalize AltSplit.sgn K L = s
    generalize AltSplit.Sm K f L = S
    generalize BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1) = T
    lib_ring
  rw [r, e]
  generalize AltSplit.sgn K L = s
  generalize AltSplit.Sm K f L = S
  generalize BooleAlt.alt K (fun k => f (L + 1 + k)) (n + 1) = T
  lib_ring

/-- **the pair = theta part + finite tail part** -/
theorem E_T (Z U V : R) (L M n : Nat) :
    VPairDec.E K (VXL.alphaL K Z L) (VXL.AL K Z L 0) (VXL.alphaL K Z (L + 1)) (VXL.AL K Z (L + 1) 0) U V M
      = K.add (K.mul (AltSplit.sgn K L)
          (AltSplit.Sm K (VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V)) (L + 1 + n)))
        (K.add (K.mul (K.add K.one K.one)
            (BooleAlt.alt K (fun k => VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V) (L + 1 + k)) (n + 1)))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z M (L + 1)))
            (K.mul (K.add (K.add U U) U) (VPairTheta.Ff K Z (M + 1) (L + 1))))
            (K.neg (K.mul U (VPairTheta.Ff K Z (M + 1) (L + 1 + 1)))))
            (K.neg (K.mul (K.add V V) (VPairTheta.Ff K Z (M + 2) (L + 1)))))
            (K.mul V (VPairTheta.Ff K Z (M + 2) (L + 1 + 1))))) := by
  rw [VPairFin.E_fin K Z U V L M,
    sm_shift K (VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V)) L n]
  generalize K.mul (AltSplit.sgn K L)
    (AltSplit.Sm K (VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V)) (L + 1 + n)) = P
  generalize BooleAlt.alt K (fun k => VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V) (L + 1 + k)) (n + 1) = T
  generalize VPairTheta.Ff K Z M (L + 1) = p0
  generalize VPairTheta.Ff K Z (M + 1) (L + 1) = p1
  generalize VPairTheta.Ff K Z (M + 2) (L + 1) = p2
  generalize VPairTheta.Ff K Z (M + 1) (L + 1 + 1) = q1
  generalize VPairTheta.Ff K Z (M + 2) (L + 1 + 1) = q2
  lib_ring

end VPairT

#print axioms VPairT.sm_shift
#print axioms VPairT.E_T
