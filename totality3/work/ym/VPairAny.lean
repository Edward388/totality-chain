/-
  ym/VPairAny — T45, G56e-4b5f (a): one antidiagonal pair (T, T+1) is nonnegative for every Z = y² ∈ [0, 1]:
  below the split (4096·Z ≤ top) from the pair certificates (VPairCov), above it from two single decreases
  (VSingleCov, needs 0 ≤ α, X, A(L+1) for L and L′).                                        (pair_any)
  Lean 4 core only, no axioms.
-/
import ym.VPairCov
import ym.VSingleCov

namespace VPairAny

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 4·y^{2k} ≥ 0 once y² ≥ 0 -/
theorem wnn (y : R) (h1 : O.le K.zero K.one) (hZ0 : O.le K.zero (pwR K y 2)) (k : Nat) :
    O.le K.zero (K.mul (cN K 4) (pwR K y (2 * k))) := by
  rw [← BDom.pwP K y 2 k]
  exact O.mul_nonneg _ _ (BDom.cnn K O h1 4) (AreaLower.pw_nn K O _ hZ0 h1 k)

/-- the three single-decrease facts for one L -/
def Good (Z : R) (L : Nat) : Prop :=
  O.le K.zero (VXL.alphaL K Z L) ∧ O.le K.zero (VXL.XL K Z L) ∧
    O.le K.zero (VCond.A K (VXL.alphaL K Z L) (VXL.AL K Z L 0) (L + 1))

theorem pair_any (y : R) (n T L L' nn S j top : Nat) (h1 : O.le K.zero K.one)
    (hZ0 : O.le K.zero (pwR K y 2)) (hZ1 : O.le (pwR K y 2) K.one)
    (hA : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))) (VXL.AL K (pwR K y 2) L (j + 1 + T)))
    (hB : ∀ j, anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) (T + 1)
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (T + 1)) * (j + 1 + (T + 1))))))
          (VXL.AL K (pwR K y 2) L' (j + 1 + (T + 1))))
    (hS : S ≤ j + 1 + T) (hM : L + 1 ≤ j + 1 + T) (hM' : L' + 1 ≤ j + 1 + (T + 1))
    (hlow : O.le (K.mul (cN K (4095 + 1)) (pwR K y 2)) (cN K top) → VPairLink.Certs K O (pwR K y 2) L L' nn S)
    (hhigh : O.le (cN K top) (K.mul (cN K (4095 + 1)) (pwR K y 2)) → Good K O (pwR K y 2) L ∧ Good K O (pwR K y 2) L') :
    O.le K.zero (K.add (VUDec.D K y n j T) (VUDec.D K y n j (T + 1))) := by
  cases O.le_total (K.mul (cN K (4095 + 1)) (pwR K y 2)) (cN K top) with
  | inl hl =>
    exact VPairCov.pair_ok K O y n T L L' nn S j h1 hZ0 hZ1 hA hB hS (wnn K O y h1 hZ0 _) (hlow hl)
  | inr hh =>
    have g := hhigh hh
    have d1 := VSingleCov.single_ok K O y n T L j h1 hZ0 hZ1 hA hM (wnn K O y h1 hZ0 _) g.1.1 g.1.2.1 g.1.2.2
    have d2 := VSingleCov.single_ok K O y n (T + 1) L' j h1 hZ0 hZ1 hB hM' (wnn K O y h1 hZ0 _) g.2.1 g.2.2.1 g.2.2.2
    have s := O.add_le_add _ _ _ _ d1 d2
    rw [K.zero_add] at s
    exact s

end VPairAny

#print axioms VPairAny.wnn
#print axioms VPairAny.pair_any
