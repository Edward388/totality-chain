/-
  lib/ExprPos.lean — T46 shared library (G1892–G1893): the rational-box check for three-variable expressions, and strict
  positivity for two- and three-variable expressions through the margin expression (N + 1)·e − 1.

    expr3_box                    triIvlOK (toRows3 e) … ⇒ 0 ≤ e(x, y, z) on a rational box
    marginE2, marginE3           (N + 1)·e − 1 as an expression
    expr2_pos_unit, expr2_pos_box, expr3_pos_unit, expr3_pos_box     0 ≤ e ∧ e ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernTriIvl
import lib.PolyExpr3

namespace LibExprPos
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernBivIvl LibBernTri LibBernTriIvl LibBernPos
  LibPolyExpr2 LibPolyExpr3

def marginE2 (e : PE2) (N : Nat) : PE2 := .add (.mul (.c (Int.ofNat (N + 1))) e) (.c (-1))
def marginE3 (e : PE3) (N : Nat) : PE3 := .add (.mul (.c (Int.ofNat (N + 1))) e) (.c (-1))

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

theorem castZ_m1 : castZ K (-1) = K.neg K.one := by
  show K.neg (K.add K.one K.zero) = K.neg K.one
  rw [show K.add K.one K.zero = K.one by lib_ring]

theorem eval_marginE2 (e : PE2) (N : Nat) (x y : R) :
    evalE2 K (marginE2 e N) x y = K.add (K.mul (castN K (N + 1)) (evalE2 K e x y)) (K.neg K.one) := by
  show K.add (K.mul (castZ K (Int.ofNat (N + 1))) (evalE2 K e x y)) (castZ K (-1)) = _
  rw [castZ_m1]; rfl

theorem eval_marginE3 (e : PE3) (N : Nat) (x y z : R) :
    evalE3 K (marginE3 e N) x y z = K.add (K.mul (castN K (N + 1)) (evalE3 K e x y z)) (K.neg K.one) := by
  show K.add (K.mul (castZ K (Int.ofNat (N + 1))) (evalE3 K e x y z)) (castZ K (-1)) = _
  rw [castZ_m1]; rfl

include h10 in
/-- **0 ≤ e(x, y, z) on a rational box (G1892).** -/
theorem expr3_box (e : PE3) (m mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int) (qn3 sn3 : Nat) (L3 : Int)
    (h : triIvlOK (toRows3 e) m mm r qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 = true) (x y z : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y))))
    (hzl : O.le K.zero (K.add (K.mul (castN K (qn3 + 1)) z) (K.neg (castZ K L3))))
    (hzh : O.le K.zero (K.add (K.add (castZ K L3) (castN K (sn3 + 1))) (K.neg (K.mul (castN K (qn3 + 1)) z)))) :
    O.le K.zero (evalE3 K e x y z) := by
  rw [eval3_toRows3]
  exact tri_ivl_sound K O h10 _ m mm r qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 h x y z hxl hxh hyl hyh hzl hzh

include h10 in
/-- **0 < e(x, y) on [0, 1]² (G1893).** -/
theorem expr2_pos_unit (e : PE2) (N mm r : Nat) (h : biOK (toRows (marginE2 e N)) mm r = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    O.le K.zero (evalE2 K e x y) ∧ evalE2 K e x y ≠ K.zero := by
  have h0 := expr2_unit K O _ mm r h x y hx hx1 hy hy1
  rw [eval_marginE2] at h0
  exact pos_of_margin K O h10 _ N h0

include h10 in
/-- **0 < e(x, y) on a rational box.** -/
theorem expr2_pos_box (e : PE2) (N mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (h : bivIvlOK (toRows (marginE2 e N)) mm r qn1 sn1 L1 qn2 sn2 L2 = true) (x y : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y)))) :
    O.le K.zero (evalE2 K e x y) ∧ evalE2 K e x y ≠ K.zero := by
  have h0 := expr2_box K O h10 _ mm r qn1 sn1 L1 qn2 sn2 L2 h x y hxl hxh hyl hyh
  rw [eval_marginE2] at h0
  exact pos_of_margin K O h10 _ N h0

include h10 in
/-- **0 < e(x, y, z) on [0, 1]³.** -/
theorem expr3_pos_unit (e : PE3) (N m mm r : Nat) (h : triOK (toRows3 (marginE3 e N)) m mm r = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    O.le K.zero (evalE3 K e x y z) ∧ evalE3 K e x y z ≠ K.zero := by
  have h0 := expr3_unit K O _ m mm r h x y z hx hx1 hy hy1 hz hz1
  rw [eval_marginE3] at h0
  exact pos_of_margin K O h10 _ N h0

include h10 in
/-- **0 < e(x, y, z) on a rational box.** -/
theorem expr3_pos_box (e : PE3) (N m mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int) (qn3 sn3 : Nat) (L3 : Int)
    (h : triIvlOK (toRows3 (marginE3 e N)) m mm r qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 = true) (x y z : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y))))
    (hzl : O.le K.zero (K.add (K.mul (castN K (qn3 + 1)) z) (K.neg (castZ K L3))))
    (hzh : O.le K.zero (K.add (K.add (castZ K L3) (castN K (sn3 + 1))) (K.neg (K.mul (castN K (qn3 + 1)) z)))) :
    O.le K.zero (evalE3 K e x y z) ∧ evalE3 K e x y z ≠ K.zero := by
  have h0 := expr3_box K O h10 _ m mm r qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 h x y z hxl hxh hyl hyh hzl hzh
  rw [eval_marginE3] at h0
  exact pos_of_margin K O h10 _ N h0

end

/-- 1 + x + y + z − xyz -/
def ex3p : PE3 := .add (.add (.add (.add (.c 1) .X) .Y) .Z) (.neg (.mul (.mul .X .Y) .Z))

/-- **Example: 0 < 1 + x + y + z − xyz on [0, 1]³** (margin 1/2, one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    O.le K.zero (evalE3 K ex3p x y z) ∧ evalE3 K ex3p x y z ≠ K.zero :=
  expr3_pos_unit K O h10 ex3p 1 1 1 0 rfl x y z hx hx1 hy hy1 hz hz1

end LibExprPos

#print axioms LibExprPos.castZ_m1
#print axioms LibExprPos.eval_marginE2
#print axioms LibExprPos.eval_marginE3
#print axioms LibExprPos.expr3_box
#print axioms LibExprPos.expr2_pos_unit
#print axioms LibExprPos.expr2_pos_box
#print axioms LibExprPos.expr3_pos_unit
#print axioms LibExprPos.expr3_pos_box
#print axioms LibExprPos.demo
