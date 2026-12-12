/-
  ym/VPairD2 — T45, G56e-4b5f (a): two consecutive antidiagonal decreases as one VPairDec.E.
  If anti_T B_j = 4 y^{2M²} AL_L(M) and anti_{T+1} B_j = 4 y^{2(M+1)²} AL_{L′}(M+1) for every j (M = j+1+T), then
      D j T + D j (T+1) = 4 y^{2M²} · E(α_L, β_L, α_{L′}, β_{L′}, Z^{2M+1}, Z^{4M+4}) M,   Z = y².
  Lean 4 core only, no axioms.
-/
import ym.VUDec
import ym.VPairDec
import ym.VXLc
import ym.GKS

namespace VPairD2

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

theorem dpair (y : R) (n T L L' : Nat)
    (hA : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))) (VXL.AL K (pwR K y 2) L (j + 1 + T)))
    (hB : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) (T + 1)
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (T + 1)) * (j + 1 + (T + 1))))))
          (VXL.AL K (pwR K y 2) L' (j + 1 + (T + 1))))
    (j : Nat) :
    K.add (VUDec.D K y n j T) (VUDec.D K y n j (T + 1))
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T)))))
          (VPairDec.E K (VXL.alphaL K (pwR K y 2) L) (VXL.AL K (pwR K y 2) L 0)
            (VXL.alphaL K (pwR K y 2) L') (VXL.AL K (pwR K y 2) L' 0)
            (pwR K (pwR K y 2) (2 * (j + 1 + T) + 1)) (pwR K (pwR K y 2) (4 * (j + 1 + T) + 4)) (j + 1 + T)) := by
  unfold VUDec.D
  rw [hA j, hA (j + 1), hB j, hB (j + 1)]
  rw [show j + 1 + 1 + T = (j + 1 + T) + 1 by lib_nat, show j + 1 + (T + 1) = (j + 1 + T) + 1 by lib_nat,
    show j + 1 + 1 + (T + 1) = (j + 1 + T) + 2 by lib_nat]
  generalize j + 1 + T = M
  rw [show 2 * ((M + 1) * (M + 1)) = 2 * (M * M) + 2 * (2 * M + 1) by lib_nat,
    show 2 * ((M + 2) * (M + 2)) = 2 * (M * M) + 2 * (4 * M + 4) by lib_nat,
    GKS.pwR_add K y (2 * (M * M)) (2 * (2 * M + 1)), GKS.pwR_add K y (2 * (M * M)) (2 * (4 * M + 4)),
    ← BDom.pwP K y 2 (2 * M + 1), ← BDom.pwP K y 2 (4 * M + 4),
    VXLc.AL_split K _ L M, VXLc.AL_split K _ L (M + 1), VXLc.AL_split K _ L' (M + 1), VXLc.AL_split K _ L' (M + 2)]
  unfold VPairDec.E
  generalize VCond.A K (VXL.alphaL K (pwR K y 2) L) (VXL.AL K (pwR K y 2) L 0) M = A0
  generalize VCond.A K (VXL.alphaL K (pwR K y 2) L) (VXL.AL K (pwR K y 2) L 0) (M + 1) = A1
  generalize VCond.A K (VXL.alphaL K (pwR K y 2) L') (VXL.AL K (pwR K y 2) L' 0) (M + 1) = B1
  generalize VCond.A K (VXL.alphaL K (pwR K y 2) L') (VXL.AL K (pwR K y 2) L' 0) (M + 2) = B2
  generalize pwR K y (2 * (M * M)) = w; generalize pwR K (pwR K y 2) (2 * M + 1) = p
  generalize pwR K (pwR K y 2) (4 * M + 4) = q; generalize cN K 4 = c
  lib_ring

end VPairD2

#print axioms VPairD2.dpair
