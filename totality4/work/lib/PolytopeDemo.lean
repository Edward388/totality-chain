/-
  lib/PolytopeDemo.lean — T46 shared library (G1970–G1971): exact Handelman certificates on polytopes {g_i ≥ 0}, produced
  by work/gen_cert.py (handel_lp: exact LP for (D + 1)·P ≡ Σ λ_α Π g_i^{α_i}; LibPsatzG.psatzGS_sound, no sign condition on
  the variables).
    pt1   0 ≤ 1 − x0² − x1² + x0x1   on the simplex x0, x1 ≥ 0, x0 + x1 ≤ 1
    pt2   0 ≤ 3 − x0 − x1 − x2 + x0x1x2 − x0x1   on [0, 1]³ ∩ {x0 + x1 ≤ 2}
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.PsatzG

namespace LibPolytopeDemo
open DetChain LibRing

theorem pt1_ok : LibPsatzG.psatzGS 0 (.add (.add (.add (.c (1)) (.neg (.pow (.v 0) 2))) (.neg (.pow (.v 1) 2))) (.mul (.v 0) (.v 1)))
    [(.v 0), (.v 1), (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))]
    [(1, [0, 0, 1], (.c (1))), (1, [0, 1, 1], (.c (1))), (1, [1, 0, 1], (.c (1))), (3, [1, 1, 0], (.c (1)))] [] [] = true := by decide +kernel

theorem pt1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hg : LibPolyN.GensNNN K O [x0, x1] [(.v 0), (.v 1), (.add (.add (.c (1)) (.neg (.v 0))) (.neg (.v 1)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.c (1)) (.neg (.pow (.v 0) 2))) (.neg (.pow (.v 1) 2))) (.mul (.v 0) (.v 1)))) :=
  LibPsatzG.psatzGS_sound K O h10 0 _ _ _ [] [] pt1_ok [x0, x1] hg trivial

theorem pt2_ok : LibPsatzG.psatzGS 0 (.add (.add (.add (.add (.add (.c (3)) (.neg (.v 0))) (.neg (.v 1))) (.neg (.v 2))) (.mul (.mul (.v 0) (.v 1)) (.v 2))) (.neg (.mul (.v 0) (.v 1))))
    [(.v 0), (.v 1), (.v 2), (.add (.c (1)) (.neg (.v 0))), (.add (.c (1)) (.neg (.v 1))), (.add (.c (1)) (.neg (.v 2))), (.add (.add (.c (2)) (.neg (.v 0))) (.neg (.v 1)))]
    [(1, [0, 0, 0, 0, 0, 1, 1], (.c (1))), (1, [0, 0, 0, 0, 2, 0, 0], (.c (1))), (1, [0, 0, 1, 1, 1, 0, 0], (.c (1))), (1, [0, 1, 0, 0, 0, 0, 1], (.c (1)))] [] [] = true := by decide +kernel

theorem pt2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (hg : LibPolyN.GensNNN K O [x0, x1, x2] [(.v 0), (.v 1), (.v 2), (.add (.c (1)) (.neg (.v 0))), (.add (.c (1)) (.neg (.v 1))), (.add (.c (1)) (.neg (.v 2))), (.add (.add (.c (2)) (.neg (.v 0))) (.neg (.v 1)))]) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.add (.c (3)) (.neg (.v 0))) (.neg (.v 1))) (.neg (.v 2))) (.mul (.mul (.v 0) (.v 1)) (.v 2))) (.neg (.mul (.v 0) (.v 1))))) :=
  LibPsatzG.psatzGS_sound K O h10 0 _ _ _ [] [] pt2_ok [x0, x1, x2] hg trivial

end LibPolytopeDemo

#print axioms LibPolytopeDemo.pt1
#print axioms LibPolytopeDemo.pt2

#print axioms LibPolytopeDemo.pt1_ok
#print axioms LibPolytopeDemo.pt2_ok
