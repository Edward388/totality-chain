/-
  lib/PolyExpr2.lean — T46 shared library (G1882–G1883): integer polynomial expressions in two variables, their computable
  expansion to rows (P(x, y) = Σ_i x^i A_i(y), rows A_i as integer lists), and the tensor Bernstein checks on expressions.

    PE2                c n | X | Y | add | mul | neg | pow
    evalE2 e x y       the value in any commutative ring
    addR, scaleRows, mulR, powR, toRows     row arithmetic (computable)
    pev2_addR, pev2_scale, pev2_mulR, pev2_powR, eval2_toRows     evalE2 e x y = pev2 (toRows e) x y
    expr2_unit         biOK (toRows e) m r ⇒ 0 ≤ e(x, y) on [0, 1]²
    expr2_box          bivIvlOK (toRows e) … ⇒ 0 ≤ e(x, y) on a rational box
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernBivIvl
import lib.PolyExpr

namespace LibPolyExpr2
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernBivIvl LibPolyExpr

inductive PE2 where
  | c (n : Int)
  | X
  | Y
  | add (a b : PE2)
  | mul (a b : PE2)
  | neg (a : PE2)
  | pow (a : PE2) (k : Nat)

def addR : List (List Int) → List (List Int) → List (List Int)
  | [], Bs => Bs
  | A :: As, [] => A :: As
  | A :: As, B :: Bs => addL A B :: addR As Bs

def scaleRows (A : List Int) : List (List Int) → List (List Int)
  | [] => []
  | B :: Bs => mulP A B :: scaleRows A Bs

def mulR : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | A :: As, Bs => addR (scaleRows A Bs) ([] :: mulR As Bs)

def powR (rows : List (List Int)) : Nat → List (List Int)
  | 0 => [[1]]
  | k + 1 => mulR (powR rows k) rows

def negR : List (List Int) → List (List Int)
  | [] => []
  | A :: As => smul (-1) A :: negR As

def toRows : PE2 → List (List Int)
  | .c n => [[n]]
  | .X => [[0], [1]]
  | .Y => [[0, 1]]
  | .add a b => addR (toRows a) (toRows b)
  | .mul a b => mulR (toRows a) (toRows b)
  | .neg a => negR (toRows a)
  | .pow a k => powR (toRows a) k

section
variable {R : Type} (K : CRing R)

def evalE2 : PE2 → R → R → R
  | .c n, _, _ => castZ K n
  | .X, x, _ => x
  | .Y, _, y => y
  | .add a b, x, y => K.add (evalE2 a x y) (evalE2 b x y)
  | .mul a b, x, y => K.mul (evalE2 a x y) (evalE2 b x y)
  | .neg a, x, y => K.neg (evalE2 a x y)
  | .pow a k, x, y => pw K (evalE2 a x y) k

theorem pev2_addR : ∀ (As Bs : List (List Int)) (x y : R), pev2 K (addR As Bs) x y = K.add (pev2 K As x y) (pev2 K Bs x y)
  | [], Bs, x, y => by show pev2 K Bs x y = K.add K.zero _; lib_ring
  | A :: As, [], x, y => by
    show pev2 K (A :: As) x y = K.add (pev2 K (A :: As) x y) K.zero
    generalize pev2 K (A :: As) x y = P; lib_ring
  | A :: As, B :: Bs, x, y => by
    show K.add (pev K (addL A B) y) (K.mul x (pev2 K (addR As Bs) x y))
      = K.add (K.add (pev K A y) (K.mul x (pev2 K As x y))) (K.add (pev K B y) (K.mul x (pev2 K Bs x y)))
    rw [pev_addL, pev2_addR As Bs x y]
    generalize pev K A y = a; generalize pev K B y = b; generalize pev2 K As x y = c; generalize pev2 K Bs x y = d; lib_ring

theorem pev2_scale (A : List Int) : ∀ (Bs : List (List Int)) (x y : R), pev2 K (scaleRows A Bs) x y = K.mul (pev K A y) (pev2 K Bs x y)
  | [], _, _ => by show K.zero = K.mul _ K.zero; lib_ring
  | B :: Bs, x, y => by
    show K.add (pev K (mulP A B) y) (K.mul x (pev2 K (scaleRows A Bs) x y)) = K.mul (pev K A y) (K.add (pev K B y) (K.mul x (pev2 K Bs x y)))
    rw [pev_mulP, pev2_scale A Bs x y]
    generalize pev K A y = a; generalize pev K B y = b; generalize pev2 K Bs x y = d; lib_ring

theorem pev2_mulR : ∀ (As Bs : List (List Int)) (x y : R), pev2 K (mulR As Bs) x y = K.mul (pev2 K As x y) (pev2 K Bs x y)
  | [], _, _, _ => by show K.zero = K.mul K.zero _; lib_ring
  | A :: As, Bs, x, y => by
    show pev2 K (addR (scaleRows A Bs) ([] :: mulR As Bs)) x y = K.mul (K.add (pev K A y) (K.mul x (pev2 K As x y))) (pev2 K Bs x y)
    rw [pev2_addR, pev2_scale]
    show K.add _ (K.add K.zero (K.mul x (pev2 K (mulR As Bs) x y))) = _
    rw [pev2_mulR As Bs x y]
    generalize pev K A y = a; generalize pev2 K As x y = c; generalize pev2 K Bs x y = d; lib_ring

theorem pev2_powR (rows : List (List Int)) (x y : R) : ∀ k, pev2 K (powR rows k) x y = pw K (pev2 K rows x y) k
  | 0 => by
    show K.add (K.add (castZ K 1) (K.mul y K.zero)) (K.mul x K.zero) = K.one
    show K.add (K.add (K.add K.one K.zero) (K.mul y K.zero)) (K.mul x K.zero) = K.one; lib_ring
  | k + 1 => by
    show pev2 K (mulR (powR rows k) rows) x y = K.mul (pw K (pev2 K rows x y) k) (pev2 K rows x y)
    rw [pev2_mulR, pev2_powR rows x y k]

theorem pev2_negR : ∀ (As : List (List Int)) (x y : R), pev2 K (negR As) x y = K.neg (pev2 K As x y)
  | [], _, _ => by show K.zero = K.neg K.zero; lib_ring
  | A :: As, x, y => by
    show K.add (pev K (smul (-1) A) y) (K.mul x (pev2 K (negR As) x y)) = K.neg (K.add (pev K A y) (K.mul x (pev2 K As x y)))
    rw [pev_smul, pev2_negR As x y]
    show K.add (K.mul (K.neg (K.add K.one K.zero)) _) _ = _
    generalize pev K A y = a; generalize pev2 K As x y = c; lib_ring

/-- **The expansion is correct:** evalE2 e x y = pev2 (toRows e) x y. -/
theorem eval2_toRows : ∀ (e : PE2) (x y : R), evalE2 K e x y = pev2 K (toRows e) x y
  | .c n, x, y => by
    show castZ K n = K.add (K.add (castZ K n) (K.mul y K.zero)) (K.mul x K.zero); generalize castZ K n = C; lib_ring
  | .X, x, y => by
    show x = K.add (K.add (castZ K 0) (K.mul y K.zero)) (K.mul x (K.add (K.add (castZ K 1) (K.mul y K.zero)) (K.mul x K.zero)))
    show x = K.add (K.add K.zero (K.mul y K.zero)) (K.mul x (K.add (K.add (K.add K.one K.zero) (K.mul y K.zero)) (K.mul x K.zero)))
    lib_ring
  | .Y, x, y => by
    show y = K.add (K.add (castZ K 0) (K.mul y (K.add (castZ K 1) (K.mul y K.zero)))) (K.mul x K.zero)
    show y = K.add (K.add K.zero (K.mul y (K.add (K.add K.one K.zero) (K.mul y K.zero)))) (K.mul x K.zero)
    lib_ring
  | .add a b, x, y => by
    show K.add (evalE2 K a x y) (evalE2 K b x y) = pev2 K (addR (toRows a) (toRows b)) x y
    rw [pev2_addR, eval2_toRows a x y, eval2_toRows b x y]
  | .mul a b, x, y => by
    show K.mul (evalE2 K a x y) (evalE2 K b x y) = pev2 K (mulR (toRows a) (toRows b)) x y
    rw [pev2_mulR, eval2_toRows a x y, eval2_toRows b x y]
  | .neg a, x, y => by
    show K.neg (evalE2 K a x y) = pev2 K (negR (toRows a)) x y
    rw [pev2_negR, eval2_toRows a x y]
  | .pow a k, x, y => by
    show pw K (evalE2 K a x y) k = pev2 K (powR (toRows a) k) x y
    rw [pev2_powR, eval2_toRows a x y]

variable (O : ORing K) (h10 : K.one ≠ K.zero)

/-- **0 ≤ e(x, y) on [0, 1]².** -/
theorem expr2_unit (e : PE2) (mm r : Nat) (h : biOK (toRows e) mm r = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) : O.le K.zero (evalE2 K e x y) := by
  rw [eval2_toRows]; exact biv_sound K O _ mm r h x y hx hx1 hy hy1

include h10 in
/-- **0 ≤ e(x, y) on a rational box.** -/
theorem expr2_box (e : PE2) (mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (h : bivIvlOK (toRows e) mm r qn1 sn1 L1 qn2 sn2 L2 = true) (x y : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y)))) :
    O.le K.zero (evalE2 K e x y) := by
  rw [eval2_toRows]; exact biv_ivl_sound K O h10 _ mm r qn1 sn1 L1 qn2 sn2 L2 h x y hxl hxh hyl hyh

end

/-- (1 − x)(1 − y) + xy -/
def ex2 : PE2 := .add (.mul (.add (.c 1) (.neg .X)) (.add (.c 1) (.neg .Y))) (.mul .X .Y)

example : toRows ex2 = [[1, -1], [-1, 2]] := rfl

/-- **Example: 0 ≤ (1 − x)(1 − y) + xy on [0, 1]²** (one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (x y : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    O.le K.zero (K.add (K.mul (K.add (castZ K 1) (K.neg x)) (K.add (castZ K 1) (K.neg y))) (K.mul x y)) :=
  expr2_unit K O ex2 1 0 rfl x y hx hx1 hy hy1

end LibPolyExpr2

#print axioms LibPolyExpr2.pev2_addR
#print axioms LibPolyExpr2.pev2_scale
#print axioms LibPolyExpr2.pev2_mulR
#print axioms LibPolyExpr2.pev2_powR
#print axioms LibPolyExpr2.pev2_negR
#print axioms LibPolyExpr2.eval2_toRows
#print axioms LibPolyExpr2.expr2_unit
#print axioms LibPolyExpr2.expr2_box
#print axioms LibPolyExpr2.demo
