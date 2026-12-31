/-
  lib/SplitDemo3.lean — T46 shared library (G1943): a three-variable bisection tree produced by work/gen_cert.py
  (split_tree): 0 ≤ 64x0² − 64x0 + 17 + 16x1² − 16x1 + 5 − x2 on [0, 1]³. The full-box Bernstein coefficients are
  negative; x0 and x1 are halved (depth 2, four leaves), each leaf is a Bernstein certificate (LibBernNWrap.bern_unit_n),
  the tree is joined by LibCellSplit.halves and split_change. Generated text below the namespace line.
  Lean 4 core only, no axioms.
-/
import lib.CellSplit

namespace LibSplitDemo3
open DetChain LibRing

theorem sd3_n2_ok : LibScaleCert.scaledF 0 (.add (.add (.add (.add (.add (.c (352)) (.mul (.c (-16)) (.v 2))) (.mul (.c (-128)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-512)) (.v 0))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 3)
    [(352, [0, 0, 0, 2, 2, 1]), (336, [0, 0, 1, 2, 2, 0]), (576, [0, 1, 0, 2, 1, 1]), (544, [0, 1, 1, 2, 1, 0]), (288, [0, 2, 0, 2, 0, 1]), (272, [0, 2, 1, 2, 0, 0]), (192, [1, 0, 0, 1, 2, 1]), (160, [1, 0, 1, 1, 2, 0]), (128, [1, 1, 0, 1, 1, 1]), (64, [1, 1, 1, 1, 1, 0]), (64, [1, 2, 0, 1, 0, 1]), (32, [1, 2, 1, 1, 0, 0]), (96, [2, 0, 0, 0, 2, 1]), (80, [2, 0, 1, 0, 2, 0]), (64, [2, 1, 0, 0, 1, 1]), (32, [2, 1, 1, 0, 1, 0]), (32, [2, 2, 0, 0, 0, 1]), (16, [2, 2, 1, 0, 0, 0])] = true := by decide +kernel

theorem sd3_n2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.add (.c (352)) (.mul (.c (-16)) (.v 2))) (.mul (.c (-128)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-512)) (.v 0))) (.mul (.c (256)) (.pow (.v 0) 2)))) := by
  exact LibBernNWrap.bern_unit_n K O h10 3 0 _ _ sd3_n2_ok _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, trivial⟩

theorem sd3_n3_ok : LibScaleCert.scaledF 0 (.add (.add (.add (.add (.c (288)) (.mul (.c (-16)) (.v 2))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-512)) (.v 0))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 3)
    [(288, [0, 0, 0, 2, 2, 1]), (272, [0, 0, 1, 2, 2, 0]), (576, [0, 1, 0, 2, 1, 1]), (544, [0, 1, 1, 2, 1, 0]), (352, [0, 2, 0, 2, 0, 1]), (336, [0, 2, 1, 2, 0, 0]), (64, [1, 0, 0, 1, 2, 1]), (32, [1, 0, 1, 1, 2, 0]), (128, [1, 1, 0, 1, 1, 1]), (64, [1, 1, 1, 1, 1, 0]), (192, [1, 2, 0, 1, 0, 1]), (160, [1, 2, 1, 1, 0, 0]), (32, [2, 0, 0, 0, 2, 1]), (16, [2, 0, 1, 0, 2, 0]), (64, [2, 1, 0, 0, 1, 1]), (32, [2, 1, 1, 0, 1, 0]), (96, [2, 2, 0, 0, 0, 1]), (80, [2, 2, 1, 0, 0, 0])] = true := by decide +kernel

theorem sd3_n3 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.c (288)) (.mul (.c (-16)) (.v 2))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-512)) (.v 0))) (.mul (.c (256)) (.pow (.v 0) 2)))) := by
  exact LibBernNWrap.bern_unit_n K O h10 3 0 _ _ sd3_n3_ok _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, trivial⟩

theorem sd3_n1_homog : LibMaskHomog.homogMaskF [false, true, false, true] 2 (.add (.add (.add (.add (.add (.mul (.c (88)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (-128)) (.v 0)) (.pow (.v 3) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2))) = true := by decide +kernel

theorem sd3_n1_c0 : LibPolyNFast.identF (.add (.add (.add (.add (.add (.c (352)) (.mul (.c (-16)) (.v 2))) (.mul (.c (-128)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-512)) (.v 0))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .v 1, .v 2, .c 2] (.add (.add (.add (.add (.add (.mul (.c (88)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (-128)) (.v 0)) (.pow (.v 3) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2)))) = true := by
  decide +kernel

theorem sd3_n1_c1 : LibPolyNFast.identF (.add (.add (.add (.add (.c (288)) (.mul (.c (-16)) (.v 2))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-512)) (.v 0))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .add (.c 1) (.v 1), .v 2, .c 2] (.add (.add (.add (.add (.add (.mul (.c (88)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (-128)) (.v 0)) (.pow (.v 3) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2)))) = true := by
  decide +kernel

theorem sd3_n1_deh : LibPolyNFast.identF (.add (.add (.add (.add (.add (.c (88)) (.mul (.c (-4)) (.v 2))) (.mul (.c (-64)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-128)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2))) (LibPsatzN.substN [.v 0, .v 1, .v 2, .c 1] (.add (.add (.add (.add (.add (.mul (.c (88)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (-128)) (.v 0)) (.pow (.v 3) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2)))) = true := by
  decide +kernel

theorem sd3_n1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.add (.c (88)) (.mul (.c (-4)) (.v 2))) (.mul (.c (-64)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-128)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))) := by
  have hq2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have hq20 : castZ K 2 ≠ K.zero := LibBernInterval.castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibCellSplit.halves K O _ x1 h1 h1' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · refine LibCellSplit.split_change K O _ _ [false, true, false, true] 2 sd3_n1_homog [.v 0, .v 1, .v 2, .c 1] [.v 0, .v 1, .v 2, .c 2] sd3_n1_deh (castZ K 2) hq2 hq20 h10
      [x0, x1, x2] [x0, t, x2] (by show [x0, t, x2, castZ K 2] = [x0, K.mul (castZ K 2) x1, x2, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ sd3_n1_c0]
    exact sd3_n2 K O h10 x0 t x2 h0 h0' ht ht1 h2 h2'
  · refine LibCellSplit.split_change K O _ _ [false, true, false, true] 2 sd3_n1_homog [.v 0, .v 1, .v 2, .c 1] [.v 0, .add (.c 1) (.v 1), .v 2, .c 2] sd3_n1_deh (castZ K 2) hq2 hq20 h10
      [x0, x1, x2] [x0, t, x2] (by show [x0, K.add (castZ K 1) t, x2, castZ K 2] = [x0, K.mul (castZ K 2) x1, x2, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ sd3_n1_c1]
    exact sd3_n3 K O h10 x0 t x2 h0 h0' ht ht1 h2 h2'

theorem sd3_n5_ok : LibScaleCert.scaledF 0 (.add (.add (.add (.add (.c (96)) (.mul (.c (-16)) (.v 2))) (.mul (.c (-128)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 3)
    [(96, [0, 0, 0, 2, 2, 1]), (80, [0, 0, 1, 2, 2, 0]), (64, [0, 1, 0, 2, 1, 1]), (32, [0, 1, 1, 2, 1, 0]), (32, [0, 2, 0, 2, 0, 1]), (16, [0, 2, 1, 2, 0, 0]), (192, [1, 0, 0, 1, 2, 1]), (160, [1, 0, 1, 1, 2, 0]), (128, [1, 1, 0, 1, 1, 1]), (64, [1, 1, 1, 1, 1, 0]), (64, [1, 2, 0, 1, 0, 1]), (32, [1, 2, 1, 1, 0, 0]), (352, [2, 0, 0, 0, 2, 1]), (336, [2, 0, 1, 0, 2, 0]), (576, [2, 1, 0, 0, 1, 1]), (544, [2, 1, 1, 0, 1, 0]), (288, [2, 2, 0, 0, 0, 1]), (272, [2, 2, 1, 0, 0, 0])] = true := by decide +kernel

theorem sd3_n5 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.c (96)) (.mul (.c (-16)) (.v 2))) (.mul (.c (-128)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (256)) (.pow (.v 0) 2)))) := by
  exact LibBernNWrap.bern_unit_n K O h10 3 0 _ _ sd3_n5_ok _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, trivial⟩

theorem sd3_n6_ok : LibScaleCert.scaledF 0 (.add (.add (.add (.c (32)) (.mul (.c (-16)) (.v 2))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 3)
    [(32, [0, 0, 0, 2, 2, 1]), (16, [0, 0, 1, 2, 2, 0]), (64, [0, 1, 0, 2, 1, 1]), (32, [0, 1, 1, 2, 1, 0]), (96, [0, 2, 0, 2, 0, 1]), (80, [0, 2, 1, 2, 0, 0]), (64, [1, 0, 0, 1, 2, 1]), (32, [1, 0, 1, 1, 2, 0]), (128, [1, 1, 0, 1, 1, 1]), (64, [1, 1, 1, 1, 1, 0]), (192, [1, 2, 0, 1, 0, 1]), (160, [1, 2, 1, 1, 0, 0]), (288, [2, 0, 0, 0, 2, 1]), (272, [2, 0, 1, 0, 2, 0]), (576, [2, 1, 0, 0, 1, 1]), (544, [2, 1, 1, 0, 1, 0]), (352, [2, 2, 0, 0, 0, 1]), (336, [2, 2, 1, 0, 0, 0])] = true := by decide +kernel

theorem sd3_n6 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.c (32)) (.mul (.c (-16)) (.v 2))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (256)) (.pow (.v 0) 2)))) := by
  exact LibBernNWrap.bern_unit_n K O h10 3 0 _ _ sd3_n6_ok _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, trivial⟩

theorem sd3_n4_homog : LibMaskHomog.homogMaskF [false, true, false, true] 2 (.add (.add (.add (.add (.mul (.c (24)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2))) = true := by decide +kernel

theorem sd3_n4_c0 : LibPolyNFast.identF (.add (.add (.add (.add (.c (96)) (.mul (.c (-16)) (.v 2))) (.mul (.c (-128)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .v 1, .v 2, .c 2] (.add (.add (.add (.add (.mul (.c (24)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2)))) = true := by
  decide +kernel

theorem sd3_n4_c1 : LibPolyNFast.identF (.add (.add (.add (.c (32)) (.mul (.c (-16)) (.v 2))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (256)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .add (.c 1) (.v 1), .v 2, .c 2] (.add (.add (.add (.add (.mul (.c (24)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2)))) = true := by
  decide +kernel

theorem sd3_n4_deh : LibPolyNFast.identF (.add (.add (.add (.add (.c (24)) (.mul (.c (-4)) (.v 2))) (.mul (.c (-64)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (64)) (.pow (.v 0) 2))) (LibPsatzN.substN [.v 0, .v 1, .v 2, .c 1] (.add (.add (.add (.add (.mul (.c (24)) (.pow (.v 3) 2)) (.mul (.mul (.c (-4)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 1)) (.v 3))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.mul (.c (64)) (.pow (.v 0) 2)) (.pow (.v 3) 2)))) = true := by
  decide +kernel

theorem sd3_n4 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.c (24)) (.mul (.c (-4)) (.v 2))) (.mul (.c (-64)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (64)) (.pow (.v 0) 2)))) := by
  have hq2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have hq20 : castZ K 2 ≠ K.zero := LibBernInterval.castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibCellSplit.halves K O _ x1 h1 h1' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · refine LibCellSplit.split_change K O _ _ [false, true, false, true] 2 sd3_n4_homog [.v 0, .v 1, .v 2, .c 1] [.v 0, .v 1, .v 2, .c 2] sd3_n4_deh (castZ K 2) hq2 hq20 h10
      [x0, x1, x2] [x0, t, x2] (by show [x0, t, x2, castZ K 2] = [x0, K.mul (castZ K 2) x1, x2, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ sd3_n4_c0]
    exact sd3_n5 K O h10 x0 t x2 h0 h0' ht ht1 h2 h2'
  · refine LibCellSplit.split_change K O _ _ [false, true, false, true] 2 sd3_n4_homog [.v 0, .v 1, .v 2, .c 1] [.v 0, .add (.c 1) (.v 1), .v 2, .c 2] sd3_n4_deh (castZ K 2) hq2 hq20 h10
      [x0, x1, x2] [x0, t, x2] (by show [x0, K.add (castZ K 1) t, x2, castZ K 2] = [x0, K.mul (castZ K 2) x1, x2, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ sd3_n4_c1]
    exact sd3_n6 K O h10 x0 t x2 h0 h0' ht ht1 h2 h2'

theorem sd3_n0_homog : LibMaskHomog.homogMaskF [true, false, false, true] 2 (.add (.add (.add (.add (.add (.mul (.c (22)) (.pow (.v 3) 2)) (.mul (.mul (.c (-1)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-16)) (.v 1)) (.pow (.v 3) 2))) (.mul (.mul (.c (16)) (.pow (.v 1) 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 3))) (.mul (.c (64)) (.pow (.v 0) 2))) = true := by decide +kernel

theorem sd3_n0_c0 : LibPolyNFast.identF (.add (.add (.add (.add (.add (.c (88)) (.mul (.c (-4)) (.v 2))) (.mul (.c (-64)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (-128)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .v 1, .v 2, .c 2] (.add (.add (.add (.add (.add (.mul (.c (22)) (.pow (.v 3) 2)) (.mul (.mul (.c (-1)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-16)) (.v 1)) (.pow (.v 3) 2))) (.mul (.mul (.c (16)) (.pow (.v 1) 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 3))) (.mul (.c (64)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem sd3_n0_c1 : LibPolyNFast.identF (.add (.add (.add (.add (.c (24)) (.mul (.c (-4)) (.v 2))) (.mul (.c (-64)) (.v 1))) (.mul (.c (64)) (.pow (.v 1) 2))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.add (.c 1) (.v 0), .v 1, .v 2, .c 2] (.add (.add (.add (.add (.add (.mul (.c (22)) (.pow (.v 3) 2)) (.mul (.mul (.c (-1)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-16)) (.v 1)) (.pow (.v 3) 2))) (.mul (.mul (.c (16)) (.pow (.v 1) 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 3))) (.mul (.c (64)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem sd3_n0_deh : LibPolyNFast.identF (.add (.add (.add (.add (.add (.c (22)) (.mul (.c (-1)) (.v 2))) (.mul (.c (-16)) (.v 1))) (.mul (.c (16)) (.pow (.v 1) 2))) (.mul (.c (-64)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2))) (LibPsatzN.substN [.v 0, .v 1, .v 2, .c 1] (.add (.add (.add (.add (.add (.mul (.c (22)) (.pow (.v 3) 2)) (.mul (.mul (.c (-1)) (.v 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-16)) (.v 1)) (.pow (.v 3) 2))) (.mul (.mul (.c (16)) (.pow (.v 1) 2)) (.pow (.v 3) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 3))) (.mul (.c (64)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem sd3_n0 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.add (.c (22)) (.mul (.c (-1)) (.v 2))) (.mul (.c (-16)) (.v 1))) (.mul (.c (16)) (.pow (.v 1) 2))) (.mul (.c (-64)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))) := by
  have hq2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have hq20 : castZ K 2 ≠ K.zero := LibBernInterval.castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibCellSplit.halves K O _ x0 h0 h0' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · refine LibCellSplit.split_change K O _ _ [true, false, false, true] 2 sd3_n0_homog [.v 0, .v 1, .v 2, .c 1] [.v 0, .v 1, .v 2, .c 2] sd3_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1, x2] [t, x1, x2] (by show [t, x1, x2, castZ K 2] = [K.mul (castZ K 2) x0, x1, x2, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ sd3_n0_c0]
    exact sd3_n1 K O h10 t x1 x2 ht ht1 h1 h1' h2 h2'
  · refine LibCellSplit.split_change K O _ _ [true, false, false, true] 2 sd3_n0_homog [.v 0, .v 1, .v 2, .c 1] [.add (.c 1) (.v 0), .v 1, .v 2, .c 2] sd3_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1, x2] [t, x1, x2] (by show [K.add (castZ K 1) t, x1, x2, castZ K 2] = [K.mul (castZ K 2) x0, x1, x2, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ sd3_n0_c1]
    exact sd3_n4 K O h10 t x1 x2 ht ht1 h1 h1' h2 h2'

end LibSplitDemo3

#print axioms LibSplitDemo3.sd3_n0

#print axioms LibSplitDemo3.sd3_n2_ok
#print axioms LibSplitDemo3.sd3_n2
#print axioms LibSplitDemo3.sd3_n3_ok
#print axioms LibSplitDemo3.sd3_n3
#print axioms LibSplitDemo3.sd3_n1_homog
#print axioms LibSplitDemo3.sd3_n1_c0
#print axioms LibSplitDemo3.sd3_n1_c1
#print axioms LibSplitDemo3.sd3_n1_deh
#print axioms LibSplitDemo3.sd3_n1
#print axioms LibSplitDemo3.sd3_n5_ok
#print axioms LibSplitDemo3.sd3_n5
#print axioms LibSplitDemo3.sd3_n6_ok
#print axioms LibSplitDemo3.sd3_n6
#print axioms LibSplitDemo3.sd3_n4_homog
#print axioms LibSplitDemo3.sd3_n4_c0
#print axioms LibSplitDemo3.sd3_n4_c1
#print axioms LibSplitDemo3.sd3_n4_deh
#print axioms LibSplitDemo3.sd3_n4
#print axioms LibSplitDemo3.sd3_n0_homog
#print axioms LibSplitDemo3.sd3_n0_c0
#print axioms LibSplitDemo3.sd3_n0_c1
#print axioms LibSplitDemo3.sd3_n0_deh
