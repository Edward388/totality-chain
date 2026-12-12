/-
  ym/VPairFin — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e7'): the pair E in closed finite form.
  With F_m(d) = (m² − d²)·Z^{d²} (VPairTheta.Ff), S = AltSplit.Sm, s = AltSplit.sgn and a = L+1:
      AL_fin   A_L(m) = s_L·S_L(F_m) − F_m(L+1)
      E_fin    E(α_L, A_L(0), α_{L+1}, A_{L+1}(0), U, V; M)
                 = s_L·S_L(h_{A,B}) + [−F_M(a) + 3U·F_{M+1}(a) − U·F_{M+1}(a+1) − 2V·F_{M+2}(a) + V·F_{M+2}(a+1)]
               with h_{A,B}(d) = (A − B·d²)·Z^{d²}, A = M² − 2U(M+1)² + V(M+2)², B = 1 − 2U + V (VPairTheta2.lin3).
  No tails: the pair is a window-L theta sum of one weight plus five boundary values.
  Lean 4 core only, no axioms.
-/
import ym.VPairTheta2

namespace VPairFin

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

theorem AL_fin (Z : R) (L m : Nat) :
    VXL.AL K Z L m
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K (VPairTheta.Ff K Z m) L)) (K.neg (VPairTheta.Ff K Z m (L + 1))) := by
  rw [VPairTheta.AL_fold K Z L m 0]
  have t : VTauPair.tau K (VPairTheta.Ff K Z m) (L + 1) 0 = VPairTheta.Ff K Z m (L + 1) := by
    show K.add (K.add (K.add K.zero (K.mul K.one (VPairTheta.Ff K Z m (L + 1 + 0))))
        (K.add K.zero (K.mul K.one (VPairTheta.Ff K Z m (L + 1 + 0))))) (K.neg (VPairTheta.Ff K Z m (L + 1))) = _
    show K.add (K.add (K.add K.zero (K.mul K.one (VPairTheta.Ff K Z m (L + 1))))
        (K.add K.zero (K.mul K.one (VPairTheta.Ff K Z m (L + 1))))) (K.neg (VPairTheta.Ff K Z m (L + 1))) = _
    generalize VPairTheta.Ff K Z m (L + 1) = p
    lib_ring
  rw [t, show L + 1 + 0 = L + 1 from rfl, VPairTheta2.Sm_succ K (VPairTheta.Ff K Z m) L, AltSplit.sgn_succ]
  have e := AltSplit.sgn_sq K L
  have r : K.mul (AltSplit.sgn K L) (K.add (AltSplit.Sm K (VPairTheta.Ff K Z m) L)
        (K.mul (K.add K.one K.one) (K.mul (K.neg (AltSplit.sgn K L)) (VPairTheta.Ff K Z m (L + 1)))))
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K (VPairTheta.Ff K Z m) L))
          (K.neg (K.mul (K.mul (AltSplit.sgn K L) (AltSplit.sgn K L)) (K.add (VPairTheta.Ff K Z m (L + 1)) (VPairTheta.Ff K Z m (L + 1))))) := by
    generalize AltSplit.sgn K L = s
    generalize AltSplit.Sm K (VPairTheta.Ff K Z m) L = S
    generalize VPairTheta.Ff K Z m (L + 1) = p
    lib_ring
  rw [r, e]
  generalize AltSplit.sgn K L = s
  generalize AltSplit.Sm K (VPairTheta.Ff K Z m) L = S
  generalize VPairTheta.Ff K Z m (L + 1) = p
  lib_ring

theorem AL_fin1 (Z : R) (L m : Nat) :
    VXL.AL K Z (L + 1) m
      = K.add (K.add (K.neg (K.mul (AltSplit.sgn K L) (AltSplit.Sm K (VPairTheta.Ff K Z m) L)))
          (K.add (VPairTheta.Ff K Z m (L + 1)) (VPairTheta.Ff K Z m (L + 1)))) (K.neg (VPairTheta.Ff K Z m (L + 1 + 1))) := by
  rw [AL_fin K Z (L + 1) m, VPairTheta2.Sm_succ K (VPairTheta.Ff K Z m) L, AltSplit.sgn_succ]
  have e := AltSplit.sgn_sq K L
  have r : K.mul (K.neg (AltSplit.sgn K L)) (K.add (AltSplit.Sm K (VPairTheta.Ff K Z m) L)
        (K.mul (K.add K.one K.one) (K.mul (K.neg (AltSplit.sgn K L)) (VPairTheta.Ff K Z m (L + 1)))))
      = K.add (K.neg (K.mul (AltSplit.sgn K L) (AltSplit.Sm K (VPairTheta.Ff K Z m) L)))
          (K.mul (K.mul (AltSplit.sgn K L) (AltSplit.sgn K L)) (K.add (VPairTheta.Ff K Z m (L + 1)) (VPairTheta.Ff K Z m (L + 1)))) := by
    generalize AltSplit.sgn K L = s
    generalize AltSplit.Sm K (VPairTheta.Ff K Z m) L = S
    generalize VPairTheta.Ff K Z m (L + 1) = p
    lib_ring
  rw [r, e]
  generalize AltSplit.sgn K L = s
  generalize AltSplit.Sm K (VPairTheta.Ff K Z m) L = S
  generalize VPairTheta.Ff K Z m (L + 1) = p
  generalize VPairTheta.Ff K Z m (L + 1 + 1) = q
  lib_ring

/-- **the pair in closed finite form** -/
theorem E_fin (Z U V : R) (L M : Nat) :
    VPairDec.E K (VXL.alphaL K Z L) (VXL.AL K Z L 0) (VXL.alphaL K Z (L + 1)) (VXL.AL K Z (L + 1) 0) U V M
      = K.add (K.mul (AltSplit.sgn K L) (AltSplit.Sm K (VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V)) L))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z M (L + 1)))
            (K.mul (K.add (K.add U U) U) (VPairTheta.Ff K Z (M + 1) (L + 1))))
            (K.neg (K.mul U (VPairTheta.Ff K Z (M + 1) (L + 1 + 1)))))
            (K.neg (K.mul (K.add V V) (VPairTheta.Ff K Z (M + 2) (L + 1)))))
            (K.mul V (VPairTheta.Ff K Z (M + 2) (L + 1 + 1)))) := by
  unfold VPairDec.E
  rw [← VXLc.AL_split K Z L M, ← VXLc.AL_split K Z L (M + 1), ← VXLc.AL_split K Z (L + 1) (M + 1),
    ← VXLc.AL_split K Z (L + 1) (M + 2),
    AL_fin1 K Z L (M + 1), AL_fin1 K Z L (M + 2), AL_fin K Z L M, AL_fin K Z L (M + 1),
    ← VPairTheta2.lin3 K Z U V M L]
  generalize AltSplit.sgn K L = s
  generalize AltSplit.Sm K (VPairTheta.Ff K Z M) L = a
  generalize AltSplit.Sm K (VPairTheta.Ff K Z (M + 1)) L = b
  generalize AltSplit.Sm K (VPairTheta.Ff K Z (M + 2)) L = c
  generalize VPairTheta.Ff K Z M (L + 1) = p0
  generalize VPairTheta.Ff K Z (M + 1) (L + 1) = p1
  generalize VPairTheta.Ff K Z (M + 2) (L + 1) = p2
  generalize VPairTheta.Ff K Z (M + 1) (L + 1 + 1) = q1
  generalize VPairTheta.Ff K Z (M + 2) (L + 1 + 1) = q2
  lib_ring

end VPairFin

#print axioms VPairFin.AL_fin
#print axioms VPairFin.AL_fin1
#print axioms VPairFin.E_fin
