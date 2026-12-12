/-
  ym/VPairCov — T45, G56e-4b5f (a): one antidiagonal pair (T, T+1) is nonnegative from the nine list certificates.
  With Z = y² ∈ [0, 1], M = j+1+T = S + t and the pair forms of VPairD2:
      0 ≤ D j T + D j (T+1)        (u = Z^{2t} ∈ [0,1] in VPairLink.pair_lists).
  Lean 4 core only, no axioms.
-/
import ym.VPairD2
import ym.VPairLink
import ym.HeatClass
import ym.AreaLower

namespace VPairCov

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pair_ok (y : R) (n T L L' nn S j : Nat) (h1 : O.le K.zero K.one)
    (hZ0 : O.le K.zero (pwR K y 2)) (hZ1 : O.le (pwR K y 2) K.one)
    (hA : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))) (VXL.AL K (pwR K y 2) L (j + 1 + T)))
    (hB : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) (T + 1)
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (T + 1)) * (j + 1 + (T + 1))))))
          (VXL.AL K (pwR K y 2) L' (j + 1 + (T + 1))))
    (hS : S ≤ j + 1 + T) (hw : O.le K.zero (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))))
    (C : VPairLink.Certs K O (pwR K y 2) L L' nn S) :
    O.le K.zero (K.add (VUDec.D K y n j T) (VUDec.D K y n j (T + 1))) := by
  rw [VPairD2.dpair K y n T L L' hA hB j]
  match Nat.le.dest hS with
  | ⟨t, ht⟩ =>
    rw [← ht] at hw ⊢
    apply O.mul_nonneg _ _ hw
    have hu0 := AreaLower.pw_nn K O (pwR K y 2) hZ0 h1 (2 * t)
    have hu1 := HeatClass.pw_le_one K O (pwR K y 2) hZ0 hZ1 (2 * t)
    have e := VPairLink.pair_lists K O (pwR K y 2) (pwR K (pwR K y 2) (2 * t)) L L' nn S t h1 hu0 hu1 C
    rw [show VSparse.val K (pwR K y 2) K.one (VPairP.lA L nn) = VXL.alphaL K (pwR K y 2) L
          from VAlpha.val_alpha K (pwR K y 2) L nn,
        show VSparse.val K (pwR K y 2) K.one (VPairP.lA L' nn) = VXL.alphaL K (pwR K y 2) L'
          from VAlpha.val_alpha K (pwR K y 2) L' nn,
        show VSparse.val K (pwR K y 2) K.one (VPairP.lB L nn) = VXL.AL K (pwR K y 2) L 0
          from VBeta.val_beta K (pwR K y 2) L nn,
        show VSparse.val K (pwR K y 2) K.one (VPairP.lB L' nn) = VXL.AL K (pwR K y 2) L' 0
          from VBeta.val_beta K (pwR K y 2) L' nn] at e
    have eU : pwR K (pwR K y 2) (2 * (S + t) + 1)
        = K.mul (LibRing.pw K (pwR K y 2) (2 * S + 1)) (pwR K (pwR K y 2) (2 * t)) := by
      rw [VXLc.pw_eq, show 2 * (S + t) + 1 = (2 * S + 1) + 2 * t by lib_nat, GKS.pwR_add K _ (2 * S + 1) (2 * t)]
    have eV : pwR K (pwR K y 2) (4 * (S + t) + 4)
        = K.mul (LibRing.pw K (pwR K y 2) (4 * S + 4))
            (K.mul (pwR K (pwR K y 2) (2 * t)) (pwR K (pwR K y 2) (2 * t))) := by
      rw [VXLc.pw_eq, show 4 * (S + t) + 4 = (4 * S + 4) + (2 * t + 2 * t) by lib_nat,
        GKS.pwR_add K _ (4 * S + 4) (2 * t + 2 * t), GKS.pwR_add K _ (2 * t) (2 * t)]
    rw [eU, eV]
    exact e

end VPairCov

#print axioms VPairCov.pair_ok
