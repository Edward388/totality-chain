/-
  ym/VPairTheta — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e5): a pair E split into theta part and tails.
  With F_m(d) = (m² − d²)·Z^{d²} (so VXL.AL Z L m is the folded sum of F_m), S = AltSplit.Sm, τ = VTauPair.tau:
      AL_fold   A_L(m) = s_L·S_{L+1+n}(F_m) + τ_{L+1}(F_m; n)                                   (every n)
      E_split   E(α_L, A_L(0), α_{L+1}, A_{L+1}(0), U, V; M)
                  = s_L·[S_{L+1+n}(F_M) − U·S_{L+1+n}(F_{M+1}) − U·S_{L+2+n}(F_{M+1}) + V·S_{L+2+n}(F_{M+2})]
                    + [τ_{L+1}(F_M) − U·τ_{L+1}(F_{M+1}) + U·τ_{L+2}(F_{M+1}) − V·τ_{L+2}(F_{M+2})]
  (the tail bracket is the left side of VPairTail.regroup with T₀ = τ_{L+1}, T₁ = τ_{L+2}, U·U₂ = V).
  Lean 4 core only, no axioms.
-/
import ym.VThetaSplit
import ym.VPairD2

namespace VPairTheta

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

/-- F_m(d) = (m² − d²)·Z^{d²} -/
def Ff (Z : R) (m d : Nat) : R := K.mul (VXL.sub K (cN K (m * m)) (cN K (d * d))) (LibRing.pw K Z (d * d))

theorem AL_fold (Z : R) (L m n : Nat) :
    VXL.AL K Z L m
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K (Ff K Z m) (L + 1 + n))) (VTauPair.tau K (Ff K Z m) (L + 1) n) :=
  VThetaSplit.fold_theta K (Ff K Z m) L n

theorem E_split (Z U V : R) (L M n : Nat) :
    VPairDec.E K (VXL.alphaL K Z L) (VXL.AL K Z L 0) (VXL.alphaL K Z (L + 1)) (VXL.AL K Z (L + 1) 0) U V M
      = K.add (K.mul (AltSplit.sgn K L)
          (K.add (K.add (K.add (AltSplit.Sm K (Ff K Z M) (L + 1 + n))
            (K.neg (K.mul U (AltSplit.Sm K (Ff K Z (M + 1)) (L + 1 + n)))))
            (K.neg (K.mul U (AltSplit.Sm K (Ff K Z (M + 1)) (L + 1 + 1 + n)))))
            (K.mul V (AltSplit.Sm K (Ff K Z (M + 2)) (L + 1 + 1 + n)))))
        (K.add (K.add (K.add (VTauPair.tau K (Ff K Z M) (L + 1) n)
            (K.neg (K.mul U (VTauPair.tau K (Ff K Z (M + 1)) (L + 1) n))))
            (K.mul U (VTauPair.tau K (Ff K Z (M + 1)) (L + 1 + 1) n)))
            (K.neg (K.mul V (VTauPair.tau K (Ff K Z (M + 2)) (L + 1 + 1) n)))) := by
  unfold VPairDec.E
  rw [← VXLc.AL_split K Z L M, ← VXLc.AL_split K Z L (M + 1), ← VXLc.AL_split K Z (L + 1) (M + 1),
    ← VXLc.AL_split K Z (L + 1) (M + 2),
    AL_fold K Z L M n, AL_fold K Z L (M + 1) n, AL_fold K Z (L + 1) (M + 1) n, AL_fold K Z (L + 1) (M + 2) n,
    AltSplit.sgn_succ]
  generalize AltSplit.sgn K L = s
  generalize AltSplit.Sm K (Ff K Z M) (L + 1 + n) = S0
  generalize AltSplit.Sm K (Ff K Z (M + 1)) (L + 1 + n) = S1
  generalize AltSplit.Sm K (Ff K Z (M + 1)) (L + 1 + 1 + n) = S1'
  generalize AltSplit.Sm K (Ff K Z (M + 2)) (L + 1 + 1 + n) = S2'
  generalize VTauPair.tau K (Ff K Z M) (L + 1) n = t0
  generalize VTauPair.tau K (Ff K Z (M + 1)) (L + 1) n = t1
  generalize VTauPair.tau K (Ff K Z (M + 1)) (L + 1 + 1) n = t1'
  generalize VTauPair.tau K (Ff K Z (M + 2)) (L + 1 + 1) n = t2'
  lib_ring

end VPairTheta

#print axioms VPairTheta.AL_fold
#print axioms VPairTheta.E_split
