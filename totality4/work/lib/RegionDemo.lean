/-
  lib/RegionDemo.lean — T46 shared library (G1947–G1948): region certificates produced by work/gen_cert.py (region_cert:
  exact two-phase simplex for constant multipliers c_j ≥ 0 such that P − Σ c_j g_j has nonnegative Bernstein
  coefficients; lib/RegionBox.region_scaled_sound).
    rg1   0 ≤ 1 − 2x0x1           on [0, 1]² ∩ {x0 + x1 ≤ 1}
    rg2   0 ≤ 3 − 4x0x1 − 2x0     on [0, 1]² ∩ {x0 + x1 ≤ 1}
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.RegionBox

namespace LibRegionDemo
open DetChain LibRing

theorem rg1_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.c (1)) (.neg (.mul (.mul (.c (2)) (.v 0)) (.v 1)))))
    (.add (.add (.add (.mul (.c (1)) (.v 1)) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (LibRegionBox.sumSG [.c (1)] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))])) = true := by decide +kernel
theorem rg1_r : LibScaleCertG.scaledG 0 (.add (.add (.mul (.c (1)) (.v 1)) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1)))
    (LibBernNWrap.unitGens 2) [(1, [0, 1, 1, 0]), (1, [1, 0, 0, 1])] = true := by decide +kernel
theorem rg1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (henv : LibDegBound.EnvUnit K O [x0, x1]) (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.c (1)) (.neg (.mul (.mul (.c (2)) (.v 0)) (.v 1))))) :=
  LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rg1_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rg1_r _ henv) ⟨(by show O.le K.zero (castZ K (1)); exact LibBernCheck.castZ_nn K O _ (by decide)), trivial⟩ hg

theorem rg2_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.add (.c (3)) (.neg (.mul (.mul (.c (4)) (.v 0)) (.v 1)))) (.neg (.mul (.c (2)) (.v 0)))))
    (.add (.add (.add (.mul (.c (3)) (.v 1)) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (LibRegionBox.sumSG [.c (3), .c (0)] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1))), (.add (.c (1)) (.neg (.v 0)))])) = true := by decide +kernel
theorem rg2_r : LibScaleCertG.scaledG 0 (.add (.add (.mul (.c (3)) (.v 1)) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))
    (LibBernNWrap.unitGens 2) [(3, [0, 1, 1, 0]), (1, [1, 0, 0, 1])] = true := by decide +kernel
theorem rg2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (henv : LibDegBound.EnvUnit K O [x0, x1]) (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1))), (.add (.c (1)) (.neg (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.c (3)) (.neg (.mul (.mul (.c (4)) (.v 0)) (.v 1)))) (.neg (.mul (.c (2)) (.v 0))))) :=
  LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rg2_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rg2_r _ henv) ⟨(by show O.le K.zero (castZ K (3)); exact LibBernCheck.castZ_nn K O _ (by decide)), (by show O.le K.zero (castZ K (0)); exact LibBernCheck.castZ_nn K O _ (by decide)), trivial⟩ hg

end LibRegionDemo

#print axioms LibRegionDemo.rg1
#print axioms LibRegionDemo.rg2

#print axioms LibRegionDemo.rg1_id
#print axioms LibRegionDemo.rg1_r
#print axioms LibRegionDemo.rg2_id
#print axioms LibRegionDemo.rg2_r
