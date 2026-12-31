/-
  lib/RayDemo.lean — T46 shared library (G1954): half-line certificates produced by work/gen_cert.py (ray_cert): with
  q·x_i = a_i + t_i (t_i ≥ 0), Q(t) = P_h(a + t, q) = q^d·P(x) has nonnegative coefficients (LibBoxN.box_change,
  LibPolyNFast2.nnG). The coefficients of P itself have mixed signs.
    ry1   0 ≤ (8x − 3)^12 + (8x − 3)³ + 1      for 8x ≥ 3 (degree 12, expanded in x)
    ry2   0 ≤ x0²x1 − x0x1 + x0² − x0 + 1      for x0 ≥ 1, x1 ≥ 0
    ry3   0 ≤ 2x0² − 2x0x1 + x1² − 2x0 + 3     for x0 ≥ 1, x1 ≥ 0 (shifted coefficients of both signs; Pólya, G1960)
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.BoxN
import lib.PolyNFast2
import lib.PolyaRay

namespace LibRayDemo
open DetChain LibRing

theorem ry1_homog : LibDegBound.homogF 12 (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.c (531415)) (.pow (.v 1) 12)) (.mul (.mul (.c (-17005896)) (.v 0)) (.pow (.v 1) 11))) (.mul (.mul (.c (249422400)) (.pow (.v 0) 2)) (.pow (.v 1) 10))) (.mul (.mul (.c (-2217092608)) (.pow (.v 0) 3)) (.pow (.v 1) 9))) (.mul (.mul (.c (13302558720)) (.pow (.v 0) 4)) (.pow (.v 1) 8))) (.mul (.mul (.c (-56757583872)) (.pow (.v 0) 5)) (.pow (.v 1) 7))) (.mul (.mul (.c (176579149824)) (.pow (.v 0) 6)) (.pow (.v 1) 6))) (.mul (.mul (.c (-403609485312)) (.pow (.v 0) 7)) (.pow (.v 1) 5))) (.mul (.mul (.c (672682475520)) (.pow (.v 0) 8)) (.pow (.v 1) 4))) (.mul (.mul (.c (-797253304320)) (.pow (.v 0) 9)) (.pow (.v 1) 3))) (.mul (.mul (.c (637802643456)) (.pow (.v 0) 10)) (.pow (.v 1) 2))) (.mul (.mul (.c (-309237645312)) (.pow (.v 0) 11)) (.v 1))) (.mul (.c (68719476736)) (.pow (.v 0) 12))) = true := by decide +kernel

theorem ry1_deh : LibPolyNFast.identF (.add (.add (.pow (.add (.mul (.c (8)) (.v 0)) (.neg (.c (3)))) 12) (.pow (.add (.mul (.c (8)) (.v 0)) (.neg (.c (3)))) 3)) (.c (1)))
    (LibPsatzN.substN [.v 0, .c 1] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.c (531415)) (.pow (.v 1) 12)) (.mul (.mul (.c (-17005896)) (.v 0)) (.pow (.v 1) 11))) (.mul (.mul (.c (249422400)) (.pow (.v 0) 2)) (.pow (.v 1) 10))) (.mul (.mul (.c (-2217092608)) (.pow (.v 0) 3)) (.pow (.v 1) 9))) (.mul (.mul (.c (13302558720)) (.pow (.v 0) 4)) (.pow (.v 1) 8))) (.mul (.mul (.c (-56757583872)) (.pow (.v 0) 5)) (.pow (.v 1) 7))) (.mul (.mul (.c (176579149824)) (.pow (.v 0) 6)) (.pow (.v 1) 6))) (.mul (.mul (.c (-403609485312)) (.pow (.v 0) 7)) (.pow (.v 1) 5))) (.mul (.mul (.c (672682475520)) (.pow (.v 0) 8)) (.pow (.v 1) 4))) (.mul (.mul (.c (-797253304320)) (.pow (.v 0) 9)) (.pow (.v 1) 3))) (.mul (.mul (.c (637802643456)) (.pow (.v 0) 10)) (.pow (.v 1) 2))) (.mul (.mul (.c (-309237645312)) (.pow (.v 0) 11)) (.v 1))) (.mul (.c (68719476736)) (.pow (.v 0) 12)))) = true := by decide +kernel

theorem ry1_q : LibPolyNFast2.identG (.add (.add (.c (68719476736)) (.mul (.c (68719476736)) (.pow (.v 0) 3))) (.mul (.c (68719476736)) (.pow (.v 0) 12)))
    (LibPsatzN.substN [.add (.c (3)) (.v 0), .c 8] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.c (531415)) (.pow (.v 1) 12)) (.mul (.mul (.c (-17005896)) (.v 0)) (.pow (.v 1) 11))) (.mul (.mul (.c (249422400)) (.pow (.v 0) 2)) (.pow (.v 1) 10))) (.mul (.mul (.c (-2217092608)) (.pow (.v 0) 3)) (.pow (.v 1) 9))) (.mul (.mul (.c (13302558720)) (.pow (.v 0) 4)) (.pow (.v 1) 8))) (.mul (.mul (.c (-56757583872)) (.pow (.v 0) 5)) (.pow (.v 1) 7))) (.mul (.mul (.c (176579149824)) (.pow (.v 0) 6)) (.pow (.v 1) 6))) (.mul (.mul (.c (-403609485312)) (.pow (.v 0) 7)) (.pow (.v 1) 5))) (.mul (.mul (.c (672682475520)) (.pow (.v 0) 8)) (.pow (.v 1) 4))) (.mul (.mul (.c (-797253304320)) (.pow (.v 0) 9)) (.pow (.v 1) 3))) (.mul (.mul (.c (637802643456)) (.pow (.v 0) 10)) (.pow (.v 1) 2))) (.mul (.mul (.c (-309237645312)) (.pow (.v 0) 11)) (.v 1))) (.mul (.c (68719476736)) (.pow (.v 0) 12)))) = true := by decide +kernel

theorem ry1_nn : LibPolyNFast2.nnG (.add (.add (.c (68719476736)) (.mul (.c (68719476736)) (.pow (.v 0) 3))) (.mul (.c (68719476736)) (.pow (.v 0) 12))) = true := by decide +kernel

theorem ry1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 t0 : R)
    (hx0 : K.add (castZ K (3)) t0 = K.mul (castZ K 8) x0)
    (ht0 : O.le K.zero t0) :
    O.le K.zero (LibPolyN.evalEN K [x0] (.add (.add (.pow (.add (.mul (.c (8)) (.v 0)) (.neg (.c (3)))) 12) (.pow (.add (.mul (.c (8)) (.v 0)) (.neg (.c (3)))) 3)) (.c (1)))) := by
  have eq1 : castZ K 8 = K.mul (castZ K 8) (castZ K 1) := by
    show castZ K 8 = K.mul (castZ K 8) (K.add K.one K.zero); generalize castZ K 8 = c; lib_ring
  refine LibBoxN.box_change K O _ _ 12 ry1_homog [.v 0, .c 1] [.add (.c (3)) (.v 0), .c 8] ry1_deh (castZ K 8)
    (LibLCHeat.castN_nonneg K O 8) (LibBernInterval.castN_succ_ne K O h10 7) h10 [x0] [t0] ⟨hx0, eq1, trivial⟩ ?_
  rw [← LibPolyNFast2.identG_sound K _ _ ry1_q]
  exact LibPolyNFast2.nnG_sound K O _ ry1_nn [t0] ⟨ht0, trivial⟩

theorem ry2_homog : LibDegBound.homogF 3 (.add (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 3)) (.mul (.mul (.c (-1)) (.v 0)) (.pow (.v 2) 2))) (.mul (.mul (.mul (.c (-1)) (.v 0)) (.v 1)) (.v 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1))) = true := by decide +kernel

theorem ry2_deh : LibPolyNFast.identF (.add (.add (.add (.add (.mul (.pow (.v 0) 2) (.v 1)) (.neg (.mul (.v 0) (.v 1)))) (.pow (.v 0) 2)) (.neg (.v 0))) (.c (1)))
    (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 3)) (.mul (.mul (.c (-1)) (.v 0)) (.pow (.v 2) 2))) (.mul (.mul (.mul (.c (-1)) (.v 0)) (.v 1)) (.v 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1)))) = true := by decide +kernel

theorem ry2_q : LibPolyNFast2.identG (.add (.add (.add (.add (.c (1)) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (1)) (.v 0)) (.v 1))) (.mul (.c (1)) (.pow (.v 0) 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1)))
    (LibPsatzN.substN [.add (.c (1)) (.v 0), .add (.c (0)) (.v 1), .c 1] (.add (.add (.add (.add (.mul (.c (1)) (.pow (.v 2) 3)) (.mul (.mul (.c (-1)) (.v 0)) (.pow (.v 2) 2))) (.mul (.mul (.mul (.c (-1)) (.v 0)) (.v 1)) (.v 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1)))) = true := by decide +kernel

theorem ry2_nn : LibPolyNFast2.nnG (.add (.add (.add (.add (.c (1)) (.mul (.c (1)) (.v 0))) (.mul (.mul (.c (1)) (.v 0)) (.v 1))) (.mul (.c (1)) (.pow (.v 0) 2))) (.mul (.mul (.c (1)) (.pow (.v 0) 2)) (.v 1))) = true := by decide +kernel

theorem ry2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 t0 t1 : R)
    (hx0 : K.add (castZ K (1)) t0 = K.mul (castZ K 1) x0)
    (hx1 : K.add (castZ K (0)) t1 = K.mul (castZ K 1) x1)
    (ht0 : O.le K.zero t0) (ht1 : O.le K.zero t1) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.add (.mul (.pow (.v 0) 2) (.v 1)) (.neg (.mul (.v 0) (.v 1)))) (.pow (.v 0) 2)) (.neg (.v 0))) (.c (1)))) := by
  have eq1 : castZ K 1 = K.mul (castZ K 1) (castZ K 1) := by
    show castZ K 1 = K.mul (castZ K 1) (K.add K.one K.zero); generalize castZ K 1 = c; lib_ring
  refine LibBoxN.box_change K O _ _ 3 ry2_homog [.v 0, .v 1, .c 1] [.add (.c (1)) (.v 0), .add (.c (0)) (.v 1), .c 1] ry2_deh (castZ K 1)
    (LibLCHeat.castN_nonneg K O 1) (LibBernInterval.castN_succ_ne K O h10 0) h10 [x0, x1] [t0, t1] ⟨hx0, hx1, eq1, trivial⟩ ?_
  rw [← LibPolyNFast2.identG_sound K _ _ ry2_q]
  exact LibPolyNFast2.nnG_sound K O _ ry2_nn [t0, t1] ⟨ht0, ht1, trivial⟩

theorem ry3_homog : LibDegBound.homogF 2 (.add (.add (.add (.add (.mul (.c (3)) (.pow (.v 2) 2)) (.mul (.c (1)) (.pow (.v 1) 2))) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2))) = true := by decide +kernel

theorem ry3_deh : LibPolyNFast.identF (.add (.add (.add (.add (.mul (.c (2)) (.pow (.v 0) 2)) (.neg (.mul (.mul (.c (2)) (.v 0)) (.v 1)))) (.pow (.v 1) 2)) (.neg (.mul (.c (2)) (.v 0)))) (.c (3)))
    (LibPsatzN.substN [.v 0, .v 1, .c 1] (.add (.add (.add (.add (.mul (.c (3)) (.pow (.v 2) 2)) (.mul (.c (1)) (.pow (.v 1) 2))) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))) = true := by decide +kernel

theorem ry3_q : LibPolyNFast2.identG (.add (.add (.add (.add (.add (.c (3)) (.mul (.c (-2)) (.v 1))) (.mul (.c (1)) (.pow (.v 1) 2))) (.mul (.c (2)) (.v 0))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))
    (LibPsatzN.substN [.add (.c (1)) (.v 0), .add (.c (0)) (.v 1), .c 1] (.add (.add (.add (.add (.mul (.c (3)) (.pow (.v 2) 2)) (.mul (.c (1)) (.pow (.v 1) 2))) (.mul (.mul (.c (-2)) (.v 0)) (.v 2))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2)))) = true := by decide +kernel

theorem ry3_nn : LibPolyaRay.polyaG 8 2 (.add (.add (.add (.add (.add (.c (3)) (.mul (.c (-2)) (.v 1))) (.mul (.c (1)) (.pow (.v 1) 2))) (.mul (.c (2)) (.v 0))) (.mul (.mul (.c (-2)) (.v 0)) (.v 1))) (.mul (.c (2)) (.pow (.v 0) 2))) = true := by decide +kernel

theorem ry3 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 t0 t1 : R)
    (hx0 : K.add (castZ K (1)) t0 = K.mul (castZ K 1) x0)
    (hx1 : K.add (castZ K (0)) t1 = K.mul (castZ K 1) x1)
    (ht0 : O.le K.zero t0) (ht1 : O.le K.zero t1) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.add (.mul (.c (2)) (.pow (.v 0) 2)) (.neg (.mul (.mul (.c (2)) (.v 0)) (.v 1)))) (.pow (.v 1) 2)) (.neg (.mul (.c (2)) (.v 0)))) (.c (3)))) := by
  have eq1 : castZ K 1 = K.mul (castZ K 1) (castZ K 1) := by
    show castZ K 1 = K.mul (castZ K 1) (K.add K.one K.zero); generalize castZ K 1 = c; lib_ring
  refine LibBoxN.box_change K O _ _ 2 ry3_homog [.v 0, .v 1, .c 1] [.add (.c (1)) (.v 0), .add (.c (0)) (.v 1), .c 1] ry3_deh (castZ K 1)
    (LibLCHeat.castN_nonneg K O 1) (LibBernInterval.castN_succ_ne K O h10 0) h10 [x0, x1] [t0, t1] ⟨hx0, hx1, eq1, trivial⟩ ?_
  rw [← LibPolyNFast2.identG_sound K _ _ ry3_q]
  exact LibPolyaRay.polyaG_sound K O h10 8 2 _ ry3_nn [t0, t1] ⟨ht0, ht1, trivial⟩

end LibRayDemo

#print axioms LibRayDemo.ry1
#print axioms LibRayDemo.ry2
#print axioms LibRayDemo.ry3

#print axioms LibRayDemo.ry1_homog
#print axioms LibRayDemo.ry1_deh
#print axioms LibRayDemo.ry1_q
#print axioms LibRayDemo.ry1_nn
#print axioms LibRayDemo.ry2_homog
#print axioms LibRayDemo.ry2_deh
#print axioms LibRayDemo.ry2_q
#print axioms LibRayDemo.ry2_nn
#print axioms LibRayDemo.ry3_homog
#print axioms LibRayDemo.ry3_deh
#print axioms LibRayDemo.ry3_q
#print axioms LibRayDemo.ry3_nn
