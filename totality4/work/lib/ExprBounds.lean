/-
  lib/ExprBounds.lean — T46 shared library (G1900–G1904): bisection checks for polynomial expressions on rational boxes,
  and two-sided rational bounds a/b ≤ e ≤ c/d for expressions in one, two and three variables.

    sub3_box                               octree bisection on every triple of unit cells ⇒ 0 ≤ P(x, y, z) on a rational box
    expr_box_sub, expr2_box_sub, expr3_box_sub     the same on expressions (1, 2, 3 variables)
    lowerE/2/3, upperE/2/3                 b·e − a and c − d·e as expressions
    le_of_nn                               0 ≤ A − B ⇒ B ≤ A
    expr_bounds, expr2_bounds, expr3_bounds     a ≤ b·e ∧ d·e ≤ c on [0, 1]ⁿ from two bisection checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SubBox2
import lib.BernSub3

namespace LibExprBounds
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernSub LibBernSub2 LibBernSub3 LibBernTri
  LibPolyExpr LibPolyExpr2 LibPolyExpr3 LibSubBox2

def lowerE (e : PE) (a b : Int) : PE := .add (.mul (.c b) e) (.neg (.c a))
def upperE (e : PE) (c d : Int) : PE := .add (.c c) (.neg (.mul (.c d) e))
def lowerE2 (e : PE2) (a b : Int) : PE2 := .add (.mul (.c b) e) (.neg (.c a))
def upperE2 (e : PE2) (c d : Int) : PE2 := .add (.c c) (.neg (.mul (.c d) e))
def lowerE3 (e : PE3) (a b : Int) : PE3 := .add (.mul (.c b) e) (.neg (.c a))
def upperE3 (e : PE3) (c d : Int) : PE3 := .add (.c c) (.neg (.mul (.c d) e))

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

theorem le_of_nn (A B : R) (h : O.le K.zero (K.add A (K.neg B))) : O.le B A := by
  have e := O.add_le_add _ _ _ _ h (O.le_refl B)
  rw [show K.add K.zero B = B by lib_ring, show K.add (K.add A (K.neg B)) B = A by lib_ring] at e
  exact e

include h10 in
/-- **Three variables:** octree bisection on every triple of unit cells ⇒ 0 ≤ P(x, y, z) on the rational box (G1901). -/
theorem sub3_box (rows3 : List (List (List Int))) (m mm r k qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (qn3 sn3 : Nat) (L3 : Int)
    (h : cellsOK (fun L1' => cellsOK (fun L2' => cellsOK (fun L3' => subOK3 rows3 m mm r k L1' qn1 L2' qn2 L3' qn3) L3 sn3)
      L2 sn2) L1 sn1 = true) (x y z : R)
    (hx : InW K O L1 qn1 sn1 x) (hy : InW K O L2 qn2 sn2 y) (hz : InW K O L3 qn3 sn3 z) : O.le K.zero (pev3 K rows3 x y z) := by
  obtain ⟨L1', h1, hI1⟩ := cells_sound K O _ qn1 x sn1 L1 h hx
  obtain ⟨L2', h2, hI2⟩ := cells_sound K O _ qn2 y sn2 L2 h1 hy
  obtain ⟨L3', h3, hI3⟩ := cells_sound K O _ qn3 z sn3 L3 h2 hz
  exact sub3_sound K O h10 rows3 m mm r k L1' qn1 L2' qn2 L3' qn3 h3 x y z hI1 hI2 hI3

include h10 in
/-- **1 variable on a rational interval (G1900).** -/
theorem expr_box_sub (e : PE) (r k qn sn : Nat) (L : Int)
    (h : cellsOK (fun L' => subOK (toList e) r k L' (qn + 1)) L sn = true) (x : R) (hw : InW K O L qn sn x) :
    O.le K.zero (evalE K e x) := by
  rw [eval_toList]; exact sub1_box K O h10 _ r k qn sn L h x hw

include h10 in
/-- **2 variables on a rational box.** -/
theorem expr2_box_sub (e : PE2) (mm r k qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (h : cellsOK (fun L1' => cellsOK (fun L2' => subOK2 (toRows e) mm r k L1' qn1 L2' qn2) L2 sn2) L1 sn1 = true) (x y : R)
    (hx : InW K O L1 qn1 sn1 x) (hy : InW K O L2 qn2 sn2 y) : O.le K.zero (evalE2 K e x y) := by
  rw [eval2_toRows]; exact sub2_box K O h10 _ mm r k qn1 sn1 L1 qn2 sn2 L2 h x y hx hy

include h10 in
/-- **3 variables on a rational box.** -/
theorem expr3_box_sub (e : PE3) (m mm r k qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int) (qn3 sn3 : Nat) (L3 : Int)
    (h : cellsOK (fun L1' => cellsOK (fun L2' => cellsOK (fun L3' => subOK3 (toRows3 e) m mm r k L1' qn1 L2' qn2 L3' qn3) L3 sn3)
      L2 sn2) L1 sn1 = true) (x y z : R)
    (hx : InW K O L1 qn1 sn1 x) (hy : InW K O L2 qn2 sn2 y) (hz : InW K O L3 qn3 sn3 z) : O.le K.zero (evalE3 K e x y z) := by
  rw [eval3_toRows3]; exact sub3_box K O h10 _ m mm r k qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 h x y z hx hy hz

include h10 in
/-- **a ≤ b·e(x) and d·e(x) ≤ c on [0, 1] (G1902).** -/
theorem expr_bounds (e : PE) (a b c d : Int) (r k : Nat) (hl : subOK (toList (lowerE e a b)) r k 0 1 = true)
    (hu : subOK (toList (upperE e c d)) r k 0 1 = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le (castZ K a) (K.mul (castZ K b) (evalE K e x)) ∧ O.le (K.mul (castZ K d) (evalE K e x)) (castZ K c) :=
  ⟨le_of_nn K O _ _ (expr_sub K O h10 _ r k hl x hx hx1), le_of_nn K O _ _ (expr_sub K O h10 _ r k hu x hx hx1)⟩

include h10 in
/-- **a ≤ b·e(x, y) and d·e(x, y) ≤ c on [0, 1]² (G1903).** -/
theorem expr2_bounds (e : PE2) (a b c d : Int) (mm r k : Nat) (hl : subOK2 (toRows (lowerE2 e a b)) mm r k 0 0 0 0 = true)
    (hu : subOK2 (toRows (upperE2 e c d)) mm r k 0 0 0 0 = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    O.le (castZ K a) (K.mul (castZ K b) (evalE2 K e x y)) ∧ O.le (K.mul (castZ K d) (evalE2 K e x y)) (castZ K c) :=
  ⟨le_of_nn K O _ _ (expr2_sub K O h10 _ mm r k hl x y hx hx1 hy hy1),
   le_of_nn K O _ _ (expr2_sub K O h10 _ mm r k hu x y hx hx1 hy hy1)⟩

include h10 in
/-- **a ≤ b·e(x, y, z) and d·e(x, y, z) ≤ c on [0, 1]³ (G1904).** -/
theorem expr3_bounds (e : PE3) (a b c d : Int) (m mm r k : Nat)
    (hl : subOK3 (toRows3 (lowerE3 e a b)) m mm r k 0 0 0 0 0 0 = true)
    (hu : subOK3 (toRows3 (upperE3 e c d)) m mm r k 0 0 0 0 0 0 = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    O.le (castZ K a) (K.mul (castZ K b) (evalE3 K e x y z)) ∧ O.le (K.mul (castZ K d) (evalE3 K e x y z)) (castZ K c) :=
  ⟨le_of_nn K O _ _ (expr3_sub K O h10 _ m mm r k hl x y z hx hx1 hy hy1 hz hz1),
   le_of_nn K O _ _ (expr3_sub K O h10 _ m mm r k hu x y z hx hx1 hy hy1 hz hz1)⟩

end

/-- e = 16·x(1 − x)·y(1 − y), with 0 ≤ e ≤ 1 on [0, 1]² (equality at the centre). -/
def eb : PE2 := .mul (.c 16) (.mul (.mul .X (.add (.c 1) (.neg .X))) (.mul .Y (.add (.c 1) (.neg .Y))))

/-- **Example: 0 ≤ 16·x(1 − x)·y(1 − y) ≤ 1 on [0, 1]²** (two `rfl` checks). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    O.le (castZ K 0) (K.mul (castZ K 1) (evalE2 K eb x y)) ∧ O.le (K.mul (castZ K 1) (evalE2 K eb x y)) (castZ K 1) :=
  expr2_bounds K O h10 eb 0 1 1 1 2 0 1 rfl rfl x y hx hx1 hy hy1

end LibExprBounds

#print axioms LibExprBounds.le_of_nn
#print axioms LibExprBounds.sub3_box
#print axioms LibExprBounds.expr_box_sub
#print axioms LibExprBounds.expr2_box_sub
#print axioms LibExprBounds.expr3_box_sub
#print axioms LibExprBounds.expr_bounds
#print axioms LibExprBounds.expr2_bounds
#print axioms LibExprBounds.expr3_bounds
#print axioms LibExprBounds.demo
