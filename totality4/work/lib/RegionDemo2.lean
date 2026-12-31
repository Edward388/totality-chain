/-
  lib/RegionDemo2.lean — T46 shared library (G1949): region certificates with polynomial multipliers, produced by
  work/gen_cert.py (region_cert2: σ_j = Σ λ x^β (1 − x)^(m − β), λ ≥ 0 by exact LP; each σ_j ≥ 0 by its own Bernstein
  certificate). Constant multipliers (region_cert) fail for both examples.
    rq1   0 ≤ x0 g + x1² g + x0 x1                  on [0, 1]² ∩ {g ≥ 0}, g = 1 − x0 − x1
    rq2   0 ≤ x0 x2 g + x1 (1 − x2) g + x0 x1 x2    on [0, 1]³ ∩ {g ≥ 0}
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.RegionBox

namespace LibRegionDemo2
open DetChain LibRing

theorem rq1_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.add (.mul (.v 0) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))) (.mul (.mul (.v 1) (.v 1)) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1))))) (.mul (.v 0) (.v 1))))
    (.add (.add (.add (.add (.add (.add (.mul (.c (1)) (.pow (.v 1) 2)) (.mul (.c (-1)) (.pow (.v 1) 3))) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (-1)) (.v 0)) (.v 1))) (.mul (.c (-1)) (.pow (.v 0) 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1))) (LibRegionBox.sumSG [(.mul (.mul (.c (1)) (.v 0)) (.v 1))] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))])) = true := by decide +kernel
theorem rq1_r : LibScaleCertG.scaledG 5 (.add (.add (.add (.add (.add (.mul (.c (1)) (.pow (.v 1) 2)) (.mul (.c (-1)) (.pow (.v 1) 3))) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (-1)) (.v 0)) (.v 1))) (.mul (.c (-1)) (.pow (.v 0) 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1)))
    (LibBernNWrap.unitGens 2) [(6, [0, 2, 2, 1]), (6, [1, 0, 1, 3]), (12, [1, 1, 1, 2]), (18, [1, 2, 1, 1]), (6, [2, 2, 0, 1])] = true := by decide +kernel
theorem rq1_s0 : LibScaleCertG.scaledG 0 (.mul (.mul (.c (1)) (.v 0)) (.v 1))
    (LibBernNWrap.unitGens 2) [(1, [1, 1, 0, 0])] = true := by decide +kernel
theorem rq1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (henv : LibDegBound.EnvUnit K O [x0, x1]) (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.mul (.v 0) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))) (.mul (.mul (.v 1) (.v 1)) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1))))) (.mul (.v 0) (.v 1)))) :=
  LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rq1_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 5 _ _ rq1_r _ henv) ⟨LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rq1_s0 _ henv, trivial⟩ hg

theorem rq2_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.add (.mul (.mul (.v 0) (.v 2)) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))) (.mul (.mul (.v 1) (.add (.c (1)) (.neg (.v 2)))) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1))))) (.mul (.mul (.v 0) (.v 1)) (.v 2))))
    (.add (.add (.mul (.mul (.c (1)) (.v 0)) (.v 2)) (.mul (.mul (.c (-1)) (.pow (.v 0) 2)) (.v 2))) (LibRegionBox.sumSG [(.add (.mul (.c (1)) (.v 1)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2)))] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))])) = true := by decide +kernel
theorem rq2_r : LibScaleCertG.scaledG 1 (.add (.mul (.mul (.c (1)) (.v 0)) (.v 2)) (.mul (.mul (.c (-1)) (.pow (.v 0) 2)) (.v 2)))
    (LibBernNWrap.unitGens 3) [(2, [1, 0, 1, 1, 2, 0]), (4, [1, 1, 1, 1, 1, 0]), (2, [1, 2, 1, 1, 0, 0])] = true := by decide +kernel
theorem rq2_s0 : LibScaleCertG.scaledG 0 (.add (.mul (.c (1)) (.v 1)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2)))
    (LibBernNWrap.unitGens 3) [(1, [0, 1, 0, 1, 0, 1]), (1, [1, 1, 0, 0, 0, 1])] = true := by decide +kernel
theorem rq2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (henv : LibDegBound.EnvUnit K O [x0, x1, x2]) (hg : LibPolyN.GensNNN K O [x0, x1, x2] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.mul (.mul (.v 0) (.v 2)) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))) (.mul (.mul (.v 1) (.add (.c (1)) (.neg (.v 2)))) (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1))))) (.mul (.mul (.v 0) (.v 1)) (.v 2)))) :=
  LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rq2_id _
    (LibScaleCertG.bern_unit_nG K O h10 3 1 _ _ rq2_r _ henv) ⟨LibScaleCertG.bern_unit_nG K O h10 3 0 _ _ rq2_s0 _ henv, trivial⟩ hg

end LibRegionDemo2

#print axioms LibRegionDemo2.rq1
#print axioms LibRegionDemo2.rq2

#print axioms LibRegionDemo2.rq1_id
#print axioms LibRegionDemo2.rq1_r
#print axioms LibRegionDemo2.rq1_s0
#print axioms LibRegionDemo2.rq2_id
#print axioms LibRegionDemo2.rq2_r
#print axioms LibRegionDemo2.rq2_s0
