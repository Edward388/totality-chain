/-
  lib/BernDemo2.lean — T46 shared library (G1895): size tests of the multivariate Bernstein checks on expressions.
    demo2   (10x − 3)²(3 + y)⁴ + (5y − 2)²(2 + x)⁴ + 1 ≥ 0 on [0, 1]²   (degree 6, quadtree depth 5, one `rfl`)
    demo3   (6x − 2)²(2 + y)² + (6y − 3)²(2 + z)² + (6z − 4)²(2 + x)² + 1 ≥ 0 on [0, 1]³   (degree 4, octree depth 3, one `rfl`)
  Lean 4 core only, no axioms.
-/
import lib.BernSub3

namespace LibBernDemo2
open DetChain LibRing YMChain LibPolyExpr2 LibPolyExpr3 LibBernSub2 LibBernSub3

def e2 : PE2 := .add (.add (.mul (.pow (.add (.mul (.c 10) .X) (.c (-3))) 2) (.pow (.add (.c 3) .Y) 4))
  (.mul (.pow (.add (.mul (.c 5) .Y) (.c (-2))) 2) (.pow (.add (.c 2) .X) 4))) (.c 1)

def e3 : PE3 := .add (.add (.add (.mul (.pow (.add (.mul (.c 6) .X) (.c (-2))) 2) (.pow (.add (.c 2) .Y) 2))
  (.mul (.pow (.add (.mul (.c 6) .Y) (.c (-3))) 2) (.pow (.add (.c 2) .Z) 2)))
  (.mul (.pow (.add (.mul (.c 6) .Z) (.c (-4))) 2) (.pow (.add (.c 2) .X) 2))) (.c 1)

theorem demo2 {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) : O.le K.zero (evalE2 K e2 x y) :=
  expr2_sub K O h10 e2 4 0 5 rfl x y hx hx1 hy hy1

theorem demo3 {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) : O.le K.zero (evalE3 K e3 x y z) :=
  expr3_sub K O h10 e3 4 4 0 3 rfl x y z hx hx1 hy hy1 hz hz1

end LibBernDemo2

#print axioms LibBernDemo2.demo2
#print axioms LibBernDemo2.demo3
