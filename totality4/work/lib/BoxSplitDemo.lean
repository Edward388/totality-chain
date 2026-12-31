/-
  lib/BoxSplitDemo.lean — T46 shared library (G1951): a rational-box inequality produced by work/gen_cert.py (box_split):
  0 ≤ 16x0² − 32x0 + 17 − 2x1 on 1/2 ≤ x0 ≤ 3/2, 0 ≤ x1 ≤ 1/2 (2x0 = 1 + 2t0, 2x1 = t1, t ∈ [0, 1]²). The box is moved to
  [0, 1]² by LibBoxN.box_change (full homogenization, Q(t) = P_h(L + s·t, 2) = 4·P(x)), and Q ≥ 0 is proved by a
  generated bisection tree (split_tree). Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.CellSplit
import lib.BoxN

namespace LibBoxSplitDemo
open DetChain LibRing

theorem bs_t_n1_ok : LibScaleCert.scaledF 0 (.add (.add (.add (.c (80)) (.mul (.c (-16)) (.v 1))) (.mul (.c (-128)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 2)
    [(80, [0, 0, 2, 1]), (64, [0, 1, 2, 0]), (32, [1, 0, 1, 1]), (16, [2, 0, 0, 1])] = true := by decide +kernel

theorem bs_t_n1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.c (80)) (.mul (.c (-16)) (.v 1))) (.mul (.c (-128)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))) := by
  exact LibBernNWrap.bern_unit_n K O h10 2 0 _ _ bs_t_n1_ok _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩

theorem bs_t_n2_ok : LibScaleCert.scaledF 0 (.add (.add (.c (16)) (.mul (.c (-16)) (.v 1))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibBernNWrap.unitGens 2)
    [(16, [0, 0, 2, 1]), (32, [1, 0, 1, 1]), (80, [2, 0, 0, 1]), (64, [2, 1, 0, 0])] = true := by decide +kernel

theorem bs_t_n2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.c (16)) (.mul (.c (-16)) (.v 1))) (.mul (.c (64)) (.pow (.v 0) 2)))) := by
  exact LibBernNWrap.bern_unit_n K O h10 2 0 _ _ bs_t_n2_ok _ ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, trivial⟩

theorem bs_t_n0_homog : LibMaskHomog.homogMaskF [true, false, true] 2 (.add (.add (.add (.mul (.c (20)) (.pow (.v 2) 2)) (.mul (.mul (.c (-4)) (.v 1)) (.pow (.v 2) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 2))) (.mul (.c (64)) (.pow (.v 0) 2))) = true := by decide +kernel

theorem bs_t_n0_c0 : LibPolyNFast.identF (.add (.add (.add (.c (80)) (.mul (.c (-16)) (.v 1))) (.mul (.c (-128)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.v 0, .v 1, .c 2] (.add (.add (.add (.mul (.c (20)) (.pow (.v 2) 2)) (.mul (.mul (.c (-4)) (.v 1)) (.pow (.v 2) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 2))) (.mul (.c (64)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem bs_t_n0_c1 : LibPolyNFast.identF (.add (.add (.c (16)) (.mul (.c (-16)) (.v 1))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.add (.c 1) (.v 0), .v 1, .c 2] (.add (.add (.add (.mul (.c (20)) (.pow (.v 2) 2)) (.mul (.mul (.c (-4)) (.v 1)) (.pow (.v 2) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 2))) (.mul (.c (64)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem bs_t_n0_deh : LibPolyNFast.identF (.add (.add (.add (.c (20)) (.mul (.c (-4)) (.v 1))) (.mul (.c (-64)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2))) (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.add (.mul (.c (20)) (.pow (.v 2) 2)) (.mul (.mul (.c (-4)) (.v 1)) (.pow (.v 2) 2))) (.mul (.mul (.c (-64)) (.v 0)) (.v 2))) (.mul (.c (64)) (.pow (.v 0) 2)))) = true := by
  decide +kernel

theorem bs_t_n0 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.c (20)) (.mul (.c (-4)) (.v 1))) (.mul (.c (-64)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))) := by
  have hq2 : O.le K.zero (castZ K 2) := LibLCHeat.castN_nonneg K O 2
  have hq20 : castZ K 2 ≠ K.zero := LibBernInterval.castN_succ_ne K O h10 1
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibCellSplit.halves K O _ x0 h0 h0' (fun t ht ht1 hx => ?_) (fun t ht ht1 hx => ?_)
  · refine LibCellSplit.split_change K O _ _ [true, false, true] 2 bs_t_n0_homog [.v 0, .v 1, .c 1] [.v 0, .v 1, .c 2] bs_t_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1] [t, x1] (by show [t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ bs_t_n0_c0]
    exact bs_t_n1 K O h10 t x1 ht ht1 h1 h1'
  · refine LibCellSplit.split_change K O _ _ [true, false, true] 2 bs_t_n0_homog [.v 0, .v 1, .c 1] [.add (.c 1) (.v 0), .v 1, .c 2] bs_t_n0_deh (castZ K 2) hq2 hq20 h10
      [x0, x1] [t, x1] (by show [K.add (castZ K 1) t, x1, castZ K 2] = [K.mul (castZ K 2) x0, x1, K.mul (castZ K 2) (castZ K 1)]; rw [← eq1, hx]) ?_
    rw [← LibPolyNFast.identF_sound K _ _ bs_t_n0_c1]
    exact bs_t_n2 K O h10 t x1 ht ht1 h1 h1'

theorem bs_homog : LibDegBound.homogF 2 (.add (.add (.add (.mul (.c (17)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 1)) (.v 2))) (.mul (.mul (.c (-32)) (.v 0)) (.v 2))) (.mul (.c (16)) (.pow (.v 0) 2))) = true := by decide +kernel

theorem bs_deh : LibPolyNFast.identF (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (32)) (.v 0)))) (.c (17))) (.neg (.mul (.c (2)) (.v 1))))
    (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.add (.mul (.c (17)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 1)) (.v 2))) (.mul (.mul (.c (-32)) (.v 0)) (.v 2))) (.mul (.c (16)) (.pow (.v 0) 2)))) = true := by decide +kernel

theorem bs_q : LibPolyNFast.identF (.add (.add (.add (.c (20)) (.mul (.c (-4)) (.v 1))) (.mul (.c (-64)) (.v 0))) (.mul (.c (64)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.add (.c (1)) (.mul (.c (2)) (.v 0)), .add (.c (0)) (.mul (.c (1)) (.v 1)), .c 2] (.add (.add (.add (.mul (.c (17)) (.pow (.v 2) 2)) (.mul (.mul (.c (-2)) (.v 1)) (.v 2))) (.mul (.mul (.c (-32)) (.v 0)) (.v 2))) (.mul (.c (16)) (.pow (.v 0) 2)))) = true := by decide +kernel

theorem bs {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 t0 t1 : R)
    (hx0 : K.add (castZ K (1)) (K.mul (castZ K (2)) t0) = K.mul (castZ K 2) x0)
    (hx1 : K.add (castZ K (0)) (K.mul (castZ K (1)) t1) = K.mul (castZ K 2) x1)
    (ht0 : O.le K.zero t0) (ht0' : O.le t0 K.one) (ht1 : O.le K.zero t1) (ht1' : O.le t1 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (32)) (.v 0)))) (.c (17))) (.neg (.mul (.c (2)) (.v 1))))) := by
  have eq1 : castZ K 2 = K.mul (castZ K 2) (castZ K 1) := by
    show castZ K 2 = K.mul (castZ K 2) (K.add K.one K.zero); generalize castZ K 2 = c; lib_ring
  refine LibBoxN.box_change K O _ _ 2 bs_homog [.v 0, .v 1, .c 1] [.add (.c (1)) (.mul (.c (2)) (.v 0)), .add (.c (0)) (.mul (.c (1)) (.v 1)), .c 2] bs_deh (castZ K 2)
    (LibLCHeat.castN_nonneg K O 2) (LibBernInterval.castN_succ_ne K O h10 1) h10 [x0, x1] [t0, t1] ⟨hx0, hx1, eq1, trivial⟩ ?_
  rw [← LibPolyNFast.identF_sound K _ _ bs_q]
  exact bs_t_n0 K O h10 t0 t1 ht0 ht0' ht1 ht1'

end LibBoxSplitDemo

#print axioms LibBoxSplitDemo.bs

#print axioms LibBoxSplitDemo.bs_t_n1_ok
#print axioms LibBoxSplitDemo.bs_t_n1
#print axioms LibBoxSplitDemo.bs_t_n2_ok
#print axioms LibBoxSplitDemo.bs_t_n2
#print axioms LibBoxSplitDemo.bs_t_n0_homog
#print axioms LibBoxSplitDemo.bs_t_n0_c0
#print axioms LibBoxSplitDemo.bs_t_n0_c1
#print axioms LibBoxSplitDemo.bs_t_n0_deh
#print axioms LibBoxSplitDemo.bs_t_n0
#print axioms LibBoxSplitDemo.bs_homog
#print axioms LibBoxSplitDemo.bs_deh
#print axioms LibBoxSplitDemo.bs_q
