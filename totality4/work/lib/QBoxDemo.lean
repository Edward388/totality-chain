/-
  lib/QBoxDemo.lean — T46 shared library (G1966): rational boxes l_i ≤ q_i·x_i ≤ u_i with cuts at integer points, produced
  by work/gen_cert.py (qbox_tree). Each piece is an exact Bernstein identity (D + 1)·P ≡ Σ λ Π g^e with generators
  q_i x_i − l_i, u_i − q_i x_i (LibPsatzG.psatzGS_sound); pieces are joined by le_total.
    qb1_p0   0 ≤ (3x0 − 1)² + x1     on 0 ≤ 3x0 ≤ 3, 0 ≤ x1 ≤ 1   (cut 3x0 = 1: the zero (1/3, 0) becomes a vertex)
    qb2_p0   0 ≤ 16x0² − 16x0 + 5 − x1  on 0 ≤ 4x0 ≤ 4, 0 ≤ x1 ≤ 1   (automatic midpoint cut 4x0 = 2)
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.PsatzG
import lib.IneqWrap

namespace LibQBoxDemo
open DetChain LibRing

theorem qb1_p1_ok : LibPsatzG.psatzGS 0 (.add (.add (.add (.mul (.c (9)) (.pow (.v 0) 2)) (.neg (.mul (.c (6)) (.v 0)))) (.c (1))) (.v 1))
    [.add (.mul (.c (3)) (.v 0)) (.neg (.c (0))), .add (.c (1)) (.neg (.mul (.c (3)) (.v 0))), .add (.mul (.c (1)) (.v 1)) (.neg (.c (0))), .add (.c (1)) (.neg (.mul (.c (1)) (.v 1)))]
    [(1, [0, 2, 0, 1], (.c (1))), (2, [0, 2, 1, 0], (.c (1))), (2, [1, 1, 1, 0], (.c (1))), (1, [2, 0, 1, 0], (.c (1)))] [] [] = true := by decide +kernel

theorem qb1_p1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hl0 : O.le (castZ K (0)) (K.mul (castZ K (3)) x0)) (hu0 : O.le (K.mul (castZ K (3)) x0) (castZ K (1))) (hl1 : O.le (castZ K (0)) (K.mul (castZ K (1)) x1)) (hu1 : O.le (K.mul (castZ K (1)) x1) (castZ K (1))) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (9)) (.pow (.v 0) 2)) (.neg (.mul (.c (6)) (.v 0)))) (.c (1))) (.v 1))) := by
  exact LibPsatzG.psatzGS_sound K O h10 0 _ _ _ [] [] qb1_p1_ok [x0, x1] ⟨LibIneqWrap.sub_nn_of_le K O _ _ hl0, LibIneqWrap.sub_nn_of_le K O _ _ hu0, LibIneqWrap.sub_nn_of_le K O _ _ hl1, LibIneqWrap.sub_nn_of_le K O _ _ hu1, trivial⟩ trivial

theorem qb1_p2_ok : LibPsatzG.psatzGS 3 (.add (.add (.add (.mul (.c (9)) (.pow (.v 0) 2)) (.neg (.mul (.c (6)) (.v 0)))) (.c (1))) (.v 1))
    [.add (.mul (.c (3)) (.v 0)) (.neg (.c (1))), .add (.c (3)) (.neg (.mul (.c (3)) (.v 0))), .add (.mul (.c (1)) (.v 1)) (.neg (.c (0))), .add (.c (1)) (.neg (.mul (.c (1)) (.v 1)))]
    [(1, [0, 2, 1, 0], (.c (1))), (2, [1, 1, 1, 0], (.c (1))), (4, [2, 0, 0, 1], (.c (1))), (5, [2, 0, 1, 0], (.c (1)))] [] [] = true := by decide +kernel

theorem qb1_p2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hl0 : O.le (castZ K (1)) (K.mul (castZ K (3)) x0)) (hu0 : O.le (K.mul (castZ K (3)) x0) (castZ K (3))) (hl1 : O.le (castZ K (0)) (K.mul (castZ K (1)) x1)) (hu1 : O.le (K.mul (castZ K (1)) x1) (castZ K (1))) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (9)) (.pow (.v 0) 2)) (.neg (.mul (.c (6)) (.v 0)))) (.c (1))) (.v 1))) := by
  exact LibPsatzG.psatzGS_sound K O h10 3 _ _ _ [] [] qb1_p2_ok [x0, x1] ⟨LibIneqWrap.sub_nn_of_le K O _ _ hl0, LibIneqWrap.sub_nn_of_le K O _ _ hu0, LibIneqWrap.sub_nn_of_le K O _ _ hl1, LibIneqWrap.sub_nn_of_le K O _ _ hu1, trivial⟩ trivial

theorem qb1_p0 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hl0 : O.le (castZ K (0)) (K.mul (castZ K (3)) x0)) (hu0 : O.le (K.mul (castZ K (3)) x0) (castZ K (3))) (hl1 : O.le (castZ K (0)) (K.mul (castZ K (1)) x1)) (hu1 : O.le (K.mul (castZ K (1)) x1) (castZ K (1))) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (9)) (.pow (.v 0) 2)) (.neg (.mul (.c (6)) (.v 0)))) (.c (1))) (.v 1))) := by
  cases O.le_total (K.mul (castZ K (3)) x0) (castZ K (1)) with
  | inl h => exact qb1_p1 K O h10 x0 x1 hl0 h hl1 hu1
  | inr h => exact qb1_p2 K O h10 x0 x1 h hu0 hl1 hu1

theorem qb2_p1_ok : LibPsatzG.psatzGS 3 (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (16)) (.v 0)))) (.c (5))) (.neg (.v 1)))
    [.add (.mul (.c (4)) (.v 0)) (.neg (.c (0))), .add (.c (2)) (.neg (.mul (.c (4)) (.v 0))), .add (.mul (.c (1)) (.v 1)) (.neg (.c (0))), .add (.c (1)) (.neg (.mul (.c (1)) (.v 1)))]
    [(5, [0, 2, 0, 1], (.c (1))), (4, [0, 2, 1, 0], (.c (1))), (2, [1, 1, 0, 1], (.c (1))), (1, [2, 0, 0, 1], (.c (1)))] [] [] = true := by decide +kernel

theorem qb2_p1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hl0 : O.le (castZ K (0)) (K.mul (castZ K (4)) x0)) (hu0 : O.le (K.mul (castZ K (4)) x0) (castZ K (2))) (hl1 : O.le (castZ K (0)) (K.mul (castZ K (1)) x1)) (hu1 : O.le (K.mul (castZ K (1)) x1) (castZ K (1))) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (16)) (.v 0)))) (.c (5))) (.neg (.v 1)))) := by
  exact LibPsatzG.psatzGS_sound K O h10 3 _ _ _ [] [] qb2_p1_ok [x0, x1] ⟨LibIneqWrap.sub_nn_of_le K O _ _ hl0, LibIneqWrap.sub_nn_of_le K O _ _ hu0, LibIneqWrap.sub_nn_of_le K O _ _ hl1, LibIneqWrap.sub_nn_of_le K O _ _ hu1, trivial⟩ trivial

theorem qb2_p2_ok : LibPsatzG.psatzGS 3 (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (16)) (.v 0)))) (.c (5))) (.neg (.v 1)))
    [.add (.mul (.c (4)) (.v 0)) (.neg (.c (2))), .add (.c (4)) (.neg (.mul (.c (4)) (.v 0))), .add (.mul (.c (1)) (.v 1)) (.neg (.c (0))), .add (.c (1)) (.neg (.mul (.c (1)) (.v 1)))]
    [(1, [0, 2, 0, 1], (.c (1))), (2, [1, 1, 0, 1], (.c (1))), (5, [2, 0, 0, 1], (.c (1))), (4, [2, 0, 1, 0], (.c (1)))] [] [] = true := by decide +kernel

theorem qb2_p2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hl0 : O.le (castZ K (2)) (K.mul (castZ K (4)) x0)) (hu0 : O.le (K.mul (castZ K (4)) x0) (castZ K (4))) (hl1 : O.le (castZ K (0)) (K.mul (castZ K (1)) x1)) (hu1 : O.le (K.mul (castZ K (1)) x1) (castZ K (1))) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (16)) (.v 0)))) (.c (5))) (.neg (.v 1)))) := by
  exact LibPsatzG.psatzGS_sound K O h10 3 _ _ _ [] [] qb2_p2_ok [x0, x1] ⟨LibIneqWrap.sub_nn_of_le K O _ _ hl0, LibIneqWrap.sub_nn_of_le K O _ _ hu0, LibIneqWrap.sub_nn_of_le K O _ _ hl1, LibIneqWrap.sub_nn_of_le K O _ _ hu1, trivial⟩ trivial

theorem qb2_p0 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (hl0 : O.le (castZ K (0)) (K.mul (castZ K (4)) x0)) (hu0 : O.le (K.mul (castZ K (4)) x0) (castZ K (4))) (hl1 : O.le (castZ K (0)) (K.mul (castZ K (1)) x1)) (hu1 : O.le (K.mul (castZ K (1)) x1) (castZ K (1))) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1] (.add (.add (.add (.mul (.c (16)) (.pow (.v 0) 2)) (.neg (.mul (.c (16)) (.v 0)))) (.c (5))) (.neg (.v 1)))) := by
  cases O.le_total (K.mul (castZ K (4)) x0) (castZ K (2)) with
  | inl h => exact qb2_p1 K O h10 x0 x1 hl0 h hl1 hu1
  | inr h => exact qb2_p2 K O h10 x0 x1 h hu0 hl1 hu1

end LibQBoxDemo

#print axioms LibQBoxDemo.qb1_p0
#print axioms LibQBoxDemo.qb2_p0

#print axioms LibQBoxDemo.qb1_p1_ok
#print axioms LibQBoxDemo.qb1_p1
#print axioms LibQBoxDemo.qb1_p2_ok
#print axioms LibQBoxDemo.qb1_p2
#print axioms LibQBoxDemo.qb2_p1_ok
#print axioms LibQBoxDemo.qb2_p1
#print axioms LibQBoxDemo.qb2_p2_ok
#print axioms LibQBoxDemo.qb2_p2
