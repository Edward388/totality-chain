/-
  lib/RegionSplitDemo.lean — T46 shared library (G1953): bisection trees with region-certificate leaves, produced by
  work/gen_cert.py (region_split). The region hypothesis g = 1 − x0 − x1 ≥ 0 is moved to each half by
  LibRegionSplit.gen_change; no region certificate with multipliers of degree ≤ 1 exists on the whole square.
    rs1_n0   0 ≤ 1 − 4x0x1                  on [0, 1]² ∩ {x0 + x1 ≤ 1}   (equality at (1/2, 1/2))
    rs2_n0   0 ≤ 1 − 2x0 + 2x0² − 2x0x1     on [0, 1]² ∩ {x0 + x1 ≤ 1}
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.RegionSplit

namespace LibRegionSplitDemo
open DetChain LibRing

theorem rs1_n1_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.c (2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))))
    (.add (.add (.add (.c (2)) (.mul (.c (-4)) (.v 0))) (.mul (.c (2)) (.pow (.v 0) 2))) (LibRegionBox.sumSG [(.mul (.c (2)) (.v 0))] [(.add (.add (.c (2)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))])) = true := by decide +kernel

theorem rs1_n1_r : LibScaleCertG.scaledG 0 (.add (.add (.c (2)) (.mul (.c (-4)) (.v 0))) (.mul (.c (2)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 2) [(2, [0, 0, 2, 2]), (4, [0, 1, 2, 1]), (2, [0, 2, 2, 0])] = true := by decide +kernel

theorem rs1_n1_s0 : LibScaleCertG.scaledG 0 (.mul (.c (2)) (.v 0))
    (LibBernNWrap.unitGens 2) [(2, [1, 0, 0, 1]), (2, [1, 1, 0, 0])] = true := by decide +kernel

theorem rs1_n1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (2)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.c (2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))) := by
  exact LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rs1_n1_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs1_n1_r _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩) ⟨LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs1_n1_s0 _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩, trivial⟩ hg

theorem rs1_n2_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.add (.c (2)) (.mul (.c (-4)) (.v 1))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))))
    (.add (.mul (.c (2)) (.pow (.v 0) 2)) (LibRegionBox.sumSG [(.add (.c (2)) (.mul (.c (2)) (.v 0)))] [(.add (.add (.c (1)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))])) = true := by decide +kernel

theorem rs1_n2_r : LibScaleCertG.scaledG 0 (.mul (.c (2)) (.pow (.v 0) 2))
    (LibBernNWrap.unitGens 2) [(2, [2, 0, 0, 2]), (4, [2, 1, 0, 1]), (2, [2, 2, 0, 0])] = true := by decide +kernel

theorem rs1_n2_s0 : LibScaleCertG.scaledG 0 (.add (.c (2)) (.mul (.c (2)) (.v 0)))
    (LibBernNWrap.unitGens 2) [(2, [0, 0, 1, 1]), (2, [0, 1, 1, 0]), (4, [1, 0, 0, 1]), (4, [1, 1, 0, 0])] = true := by decide +kernel

theorem rs1_n2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.c (2)) (.mul (.c (-4)) (.v 1))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))) := by
  exact LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rs1_n2_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs1_n2_r _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩) ⟨LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs1_n2_s0 _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩, trivial⟩ hg

theorem rs1_n0_homog : LibMaskHomog.homogMaskF [true, false, true] 1 (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) = true := by decide +kernel

theorem rs1_n0_deh : LibPolyNFast.identF (.add (.c (1)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))) = true := by
  decide +kernel

theorem rs1_n0_c0 : LibPolyNFast2.identG (.add (.c (2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))
    (LibPsatzN.substN [.v 0, .v 1, .c 2] (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))) = true := by
  decide +kernel

theorem rs1_n0_c1 : LibPolyNFast2.identG (.add (.add (.c (2)) (.mul (.c (-4)) (.v 1))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))
    (LibPsatzN.substN [.add (.c 1) (.v 0), .v 1, .c 2] (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))) = true := by
  decide +kernel

theorem rs1_n0_g0_homog : LibMaskHomog.homogMaskF [true, false, true] 1 (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0))) = true := by decide +kernel

theorem rs1_n0_g0_deh : LibPolyNFast.identF (.add (.add (.c (1)) (.mul (.c (-1)) (.v 1))) (.mul (.c (-1)) (.v 0))) (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0)))) = true := by
  decide +kernel

theorem rs1_n0_g0_c0 : LibPolyNFast2.identG (.add (.add (.c (2)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))
    (LibPsatzN.substN [.v 0, .v 1, .c 2] (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0)))) = true := by
  decide +kernel

theorem rs1_n0_g0_c1 : LibPolyNFast2.identG (.add (.add (.c (1)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))
    (LibPsatzN.substN [.add (.c 1) (.v 0), .v 1, .c 2] (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0)))) = true := by
  decide +kernel

theorem rs1_n0 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.mul (.c (-1)) (.v 1))) (.mul (.c (-1)) (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.c (1)) (.mul (.mul (.c (-4)) (.v 0)) (.v 1)))) := by
  have hq2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have hq20 : castZ K 2 ≠ K.zero := LibBernInterval.castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibCellSplit.halves K O _ x0 h0 h0' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · have hr : LibPsatzN.evs K [t, x1] [.v 0, .v 1, .c 2] = LibMaskHomog.scMask K (castZ K 2) [true, false, true] (LibPsatzN.evs K [x0, x1] [.v 0, .v 1, .c 1]) := by
      show [t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]
    refine LibCellSplit.split_change K O _ _ [true, false, true] 1 rs1_n0_homog [.v 0, .v 1, .c 1] [.v 0, .v 1, .c 2] rs1_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1] [t, x1] hr ?_
    rw [← LibPolyNFast2.identG_sound K _ _ rs1_n0_c0]
    exact rs1_n1 K O h10 t x1 ht ht1 h1 h1'
      ⟨(by rw [LibPolyNFast2.identG_sound K _ _ rs1_n0_g0_c0]; exact LibRegionSplit.gen_change K O _ _ [true, false, true] 1 rs1_n0_g0_homog [.v 0, .v 1, .c 1] [.v 0, .v 1, .c 2] rs1_n0_g0_deh (castZ K 2) hq2 [x0, x1] [t, x1] hr hg.1), trivial⟩
  · have hr : LibPsatzN.evs K [t, x1] [.add (.c 1) (.v 0), .v 1, .c 2] = LibMaskHomog.scMask K (castZ K 2) [true, false, true] (LibPsatzN.evs K [x0, x1] [.v 0, .v 1, .c 1]) := by
      show [K.add (castZ K 1) t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]
    refine LibCellSplit.split_change K O _ _ [true, false, true] 1 rs1_n0_homog [.v 0, .v 1, .c 1] [.add (.c 1) (.v 0), .v 1, .c 2] rs1_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1] [t, x1] hr ?_
    rw [← LibPolyNFast2.identG_sound K _ _ rs1_n0_c1]
    exact rs1_n2 K O h10 t x1 ht ht1 h1 h1'
      ⟨(by rw [LibPolyNFast2.identG_sound K _ _ rs1_n0_g0_c1]; exact LibRegionSplit.gen_change K O _ _ [true, false, true] 1 rs1_n0_g0_homog [.v 0, .v 1, .c 1] [.add (.c 1) (.v 0), .v 1, .c 2] rs1_n0_g0_deh (castZ K 2) hq2 [x0, x1] [t, x1] hr hg.1), trivial⟩

theorem rs2_n1_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.add (.add (.c (4)) (.mul (.c (-4)) (.v 0))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2))))
    (.add (.add (.add (.c (4)) (.mul (.c (-8)) (.v 0))) (.mul (.c (4)) (.pow (.v 0) 2))) (LibRegionBox.sumSG [(.mul (.c (2)) (.v 0))] [(.add (.add (.c (2)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))])) = true := by decide +kernel

theorem rs2_n1_r : LibScaleCertG.scaledG 0 (.add (.add (.c (4)) (.mul (.c (-8)) (.v 0))) (.mul (.c (4)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 2) [(4, [0, 0, 2, 2]), (8, [0, 1, 2, 1]), (4, [0, 2, 2, 0])] = true := by decide +kernel

theorem rs2_n1_s0 : LibScaleCertG.scaledG 0 (.mul (.c (2)) (.v 0))
    (LibBernNWrap.unitGens 2) [(2, [1, 0, 0, 1]), (2, [1, 1, 0, 0])] = true := by decide +kernel

theorem rs2_n1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (2)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.c (4)) (.mul (.c (-4)) (.v 0))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))) := by
  exact LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rs2_n1_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs2_n1_r _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩) ⟨LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs2_n1_s0 _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩, trivial⟩ hg

theorem rs2_n2_id : LibPolyNFast2.identG (.mul (.c (Int.ofNat (0 + 1))) (.add (.add (.add (.c (2)) (.mul (.c (-4)) (.v 1))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2))))
    (.add (.mul (.c (4)) (.pow (.v 0) 2)) (LibRegionBox.sumSG [(.add (.c (2)) (.mul (.c (2)) (.v 0)))] [(.add (.add (.c (1)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))])) = true := by decide +kernel

theorem rs2_n2_r : LibScaleCertG.scaledG 0 (.mul (.c (4)) (.pow (.v 0) 2))
    (LibBernNWrap.unitGens 2) [(4, [2, 0, 0, 2]), (8, [2, 1, 0, 1]), (4, [2, 2, 0, 0])] = true := by decide +kernel

theorem rs2_n2_s0 : LibScaleCertG.scaledG 0 (.add (.c (2)) (.mul (.c (2)) (.v 0)))
    (LibBernNWrap.unitGens 2) [(2, [0, 0, 1, 1]), (2, [0, 1, 1, 0]), (4, [1, 0, 0, 1]), (4, [1, 1, 0, 0])] = true := by decide +kernel

theorem rs2_n2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.c (2)) (.mul (.c (-4)) (.v 1))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))) := by
  exact LibRegionBox.region_scaled_sound K O h10 0 _ _ _ _ rs2_n2_id _
    (LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs2_n2_r _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩) ⟨LibScaleCertG.bern_unit_nG K O h10 2 0 _ _ rs2_n2_s0 _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩, trivial⟩ hg

theorem rs2_n0_homog : LibMaskHomog.homogMaskF [true, false, true] 2 (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.mul (.c (-2)) (.v 0)) (.v 1)) (.v 2))) (.mul (.c (2)) (.pow (.v 0) 2))) = true := by decide +kernel

theorem rs2_n0_deh : LibPolyNFast.identF (.add (.add (.add (.c (1)) (.mul (.c (-2)) (.v 0))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2))) (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.mul (.c (-2)) (.v 0)) (.v 1)) (.v 2))) (.mul (.c (2)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem rs2_n0_c0 : LibPolyNFast2.identG (.add (.add (.add (.c (4)) (.mul (.c (-4)) (.v 0))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .v 1, .c 2] (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.mul (.c (-2)) (.v 0)) (.v 1)) (.v 2))) (.mul (.c (2)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem rs2_n0_c1 : LibPolyNFast2.identG (.add (.add (.add (.c (2)) (.mul (.c (-4)) (.v 1))) (.mul (.mul (.c (-4)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.add (.c 1) (.v 0), .v 1, .c 2] (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.mul (.c (-2)) (.v 0)) (.v 1)) (.v 2))) (.mul (.c (2)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem rs2_n0_g0_homog : LibMaskHomog.homogMaskF [true, false, true] 1 (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0))) = true := by decide +kernel

theorem rs2_n0_g0_deh : LibPolyNFast.identF (.add (.add (.c (1)) (.mul (.c (-1)) (.v 1))) (.mul (.c (-1)) (.v 0))) (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0)))) = true := by
  decide +kernel

theorem rs2_n0_g0_c0 : LibPolyNFast2.identG (.add (.add (.c (2)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))
    (LibPsatzN.substN [.v 0, .v 1, .c 2] (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0)))) = true := by
  decide +kernel

theorem rs2_n0_g0_c1 : LibPolyNFast2.identG (.add (.add (.c (1)) (.mul (.c (-2)) (.v 1))) (.mul (.c (-1)) (.v 0)))
    (LibPsatzN.substN [.add (.c 1) (.v 0), .v 1, .c 2] (.add (.add (.mul (.c (1)) (.v 2)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))) (.mul (.c (-1)) (.v 0)))) = true := by
  decide +kernel

theorem rs2_n0 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.add (.add (.c (1)) (.mul (.c (-1)) (.v 1))) (.mul (.c (-1)) (.v 0)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.c (1)) (.mul (.c (-2)) (.v 0))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))) := by
  have hq2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have hq20 : castZ K 2 ≠ K.zero := LibBernInterval.castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibCellSplit.halves K O _ x0 h0 h0' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · have hr : LibPsatzN.evs K [t, x1] [.v 0, .v 1, .c 2] = LibMaskHomog.scMask K (castZ K 2) [true, false, true] (LibPsatzN.evs K [x0, x1] [.v 0, .v 1, .c 1]) := by
      show [t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]
    refine LibCellSplit.split_change K O _ _ [true, false, true] 2 rs2_n0_homog [.v 0, .v 1, .c 1] [.v 0, .v 1, .c 2] rs2_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1] [t, x1] hr ?_
    rw [← LibPolyNFast2.identG_sound K _ _ rs2_n0_c0]
    exact rs2_n1 K O h10 t x1 ht ht1 h1 h1'
      ⟨(by rw [LibPolyNFast2.identG_sound K _ _ rs2_n0_g0_c0]; exact LibRegionSplit.gen_change K O _ _ [true, false, true] 1 rs2_n0_g0_homog [.v 0, .v 1, .c 1] [.v 0, .v 1, .c 2] rs2_n0_g0_deh (castZ K 2) hq2 [x0, x1] [t, x1] hr hg.1), trivial⟩
  · have hr : LibPsatzN.evs K [t, x1] [.add (.c 1) (.v 0), .v 1, .c 2] = LibMaskHomog.scMask K (castZ K 2) [true, false, true] (LibPsatzN.evs K [x0, x1] [.v 0, .v 1, .c 1]) := by
      show [K.add (castZ K 1) t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]
    refine LibCellSplit.split_change K O _ _ [true, false, true] 2 rs2_n0_homog [.v 0, .v 1, .c 1] [.add (.c 1) (.v 0), .v 1, .c 2] rs2_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1] [t, x1] hr ?_
    rw [← LibPolyNFast2.identG_sound K _ _ rs2_n0_c1]
    exact rs2_n2 K O h10 t x1 ht ht1 h1 h1'
      ⟨(by rw [LibPolyNFast2.identG_sound K _ _ rs2_n0_g0_c1]; exact LibRegionSplit.gen_change K O _ _ [true, false, true] 1 rs2_n0_g0_homog [.v 0, .v 1, .c 1] [.add (.c 1) (.v 0), .v 1, .c 2] rs2_n0_g0_deh (castZ K 2) hq2 [x0, x1] [t, x1] hr hg.1), trivial⟩

end LibRegionSplitDemo

#print axioms LibRegionSplitDemo.rs1_n0
#print axioms LibRegionSplitDemo.rs2_n0

#print axioms LibRegionSplitDemo.rs1_n1_id
#print axioms LibRegionSplitDemo.rs1_n1_r
#print axioms LibRegionSplitDemo.rs1_n1_s0
#print axioms LibRegionSplitDemo.rs1_n1
#print axioms LibRegionSplitDemo.rs1_n2_id
#print axioms LibRegionSplitDemo.rs1_n2_r
#print axioms LibRegionSplitDemo.rs1_n2_s0
#print axioms LibRegionSplitDemo.rs1_n2
#print axioms LibRegionSplitDemo.rs1_n0_homog
#print axioms LibRegionSplitDemo.rs1_n0_deh
#print axioms LibRegionSplitDemo.rs1_n0_c0
#print axioms LibRegionSplitDemo.rs1_n0_c1
#print axioms LibRegionSplitDemo.rs1_n0_g0_homog
#print axioms LibRegionSplitDemo.rs1_n0_g0_deh
#print axioms LibRegionSplitDemo.rs1_n0_g0_c0
#print axioms LibRegionSplitDemo.rs1_n0_g0_c1
#print axioms LibRegionSplitDemo.rs2_n1_id
#print axioms LibRegionSplitDemo.rs2_n1_r
#print axioms LibRegionSplitDemo.rs2_n1_s0
#print axioms LibRegionSplitDemo.rs2_n1
#print axioms LibRegionSplitDemo.rs2_n2_id
#print axioms LibRegionSplitDemo.rs2_n2_r
#print axioms LibRegionSplitDemo.rs2_n2_s0
#print axioms LibRegionSplitDemo.rs2_n2
#print axioms LibRegionSplitDemo.rs2_n0_homog
#print axioms LibRegionSplitDemo.rs2_n0_deh
#print axioms LibRegionSplitDemo.rs2_n0_c0
#print axioms LibRegionSplitDemo.rs2_n0_c1
#print axioms LibRegionSplitDemo.rs2_n0_g0_homog
#print axioms LibRegionSplitDemo.rs2_n0_g0_deh
#print axioms LibRegionSplitDemo.rs2_n0_g0_c0
#print axioms LibRegionSplitDemo.rs2_n0_g0_c1
