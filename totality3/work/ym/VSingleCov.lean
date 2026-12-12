/-
  ym/VSingleCov — T45, G56e-4b5f (a): one antidiagonal decrease on its own (the range Z near 1).
  If anti_T B_j = 4 y^{2M²} AL_L(M) (M = j+1+T, every j), Z = y² ∈ [0,1], 0 ≤ α_L, 0 ≤ X_L, 0 ≤ A_L(L+1)
  and L + 1 ≤ M, then 0 ≤ D j T.                                                     (single_ok)
  Lean 4 core only, no axioms.
-/
import ym.VPairD2
import ym.B2Box
import ym.N0Close

namespace VSingleCov

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem A_mono (h1 : O.le K.zero K.one) (α β : R) (hα : O.le K.zero α) (S M : Nat) (h : S ≤ M) :
    O.le (VCond.A K α β S) (VCond.A K α β M) := by
  unfold VCond.A
  exact O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ _ (VCond.sq_mono K O h1 S M h) hα) (O.le_refl _)

theorem single_ok (y : R) (n T L j : Nat) (h1 : O.le K.zero K.one)
    (hZ0 : O.le K.zero (pwR K y 2)) (hZ1 : O.le (pwR K y 2) K.one)
    (hA : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))) (VXL.AL K (pwR K y 2) L (j + 1 + T)))
    (hM : L + 1 ≤ j + 1 + T) (hw : O.le K.zero (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))))
    (hα : O.le K.zero (VXL.alphaL K (pwR K y 2) L)) (hX : O.le K.zero (VXL.XL K (pwR K y 2) L))
    (hA0 : O.le K.zero (VCond.A K (VXL.alphaL K (pwR K y 2) L) (VXL.AL K (pwR K y 2) L 0) (L + 1))) :
    O.le K.zero (VUDec.D K y n j T) := by
  unfold VUDec.D
  rw [hA j, hA (j + 1), show j + 1 + 1 + T = (j + 1 + T) + 1 by lib_nat]
  generalize hMd : j + 1 + T = M at hM hw ⊢
  rw [show 2 * ((M + 1) * (M + 1)) = 2 * (M * M) + 2 * (2 * M + 1) by lib_nat,
    GKS.pwR_add K y (2 * (M * M)) (2 * (2 * M + 1)), ← BDom.pwP K y 2 (2 * M + 1),
    VXLc.AL_split K _ L M, VXLc.AL_split K _ L (M + 1)]
  have hAM := O.le_trans _ _ _ hA0 (A_mono K O h1 _ _ hα (L + 1) M hM)
  have st := VCond.step K O h1 (pwR K y 2) hZ0 hZ1 _ _ (L + 1) M hM
    (Or.inr (VXLc.cond_of_XL K O (pwR K y 2) L hX)) hAM
  have d := O.mul_nonneg _ _ hw (B2Box.sub_nn K O _ _ st)
  refine O.le_trans _ _ _ d (N0Close.le_eq K O _ _ ?_)
  generalize VCond.A K (VXL.alphaL K (pwR K y 2) L) (VXL.AL K (pwR K y 2) L 0) M = A0
  generalize VCond.A K (VXL.alphaL K (pwR K y 2) L) (VXL.AL K (pwR K y 2) L 0) (M + 1) = A1
  generalize pwR K y (2 * (M * M)) = w; generalize pwR K (pwR K y 2) (2 * M + 1) = p; generalize cN K 4 = c
  lib_ring

end VSingleCov

#print axioms VSingleCov.A_mono
#print axioms VSingleCov.single_ok
