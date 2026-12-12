/-
  lib/PolyExpr.lean — T46 shared library (G1880–G1881): integer polynomial expressions as syntax, a computable expansion to
  coefficient lists, and the Bernstein checks applied to an expression directly (no separate ring identity for the expansion).

    PE                 c n | X | add | mul | neg | pow       (syntax)
    evalE e x          its value in any commutative ring
    mulP, powP, toList multiplication, powers, expansion (integer lists, low degree first)
    pev_cons0, pev_mulP, pev_powP, eval_toList     evalE e x = Σ_i (toList e)_i x^i
    expr_unit, expr_ivl, expr_sub, expr_pos_sub     0 ≤ e(x) (resp. 0 < e(x)) from a check on toList e
    demo               (10x − 3)²(3 + x)^10 + 1 ≥ 0 on [0, 1], written as a ring expression (G1884)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernPos

namespace LibPolyExpr
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernSub LibBernPos

inductive PE where
  | c (n : Int)
  | X
  | add (a b : PE)
  | mul (a b : PE)
  | neg (a : PE)
  | pow (a : PE) (k : Nat)

def mulP : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => addL (smul a b) (0 :: mulP as b)

def powP (l : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => mulP (powP l k) l

def toList : PE → List Int
  | .c n => [n]
  | .X => [0, 1]
  | .add a b => addL (toList a) (toList b)
  | .mul a b => mulP (toList a) (toList b)
  | .neg a => smul (-1) (toList a)
  | .pow a k => powP (toList a) k

section
variable {R : Type} (K : CRing R)

def evalE : PE → R → R
  | .c n, _ => castZ K n
  | .X, x => x
  | .add a b, x => K.add (evalE a x) (evalE b x)
  | .mul a b, x => K.mul (evalE a x) (evalE b x)
  | .neg a, x => K.neg (evalE a x)
  | .pow a k, x => pw K (evalE a x) k

theorem pev_cons0 (l : List Int) (x : R) : pev K (0 :: l) x = K.mul x (pev K l x) := by
  show K.add K.zero (K.mul x (pev K l x)) = _; generalize pev K l x = P; lib_ring

theorem pev_mulP : ∀ (a b : List Int) (x : R), pev K (mulP a b) x = K.mul (pev K a x) (pev K b x)
  | [], _, _ => by show K.zero = K.mul K.zero _; lib_ring
  | a :: as, b, x => by
    show pev K (addL (smul a b) (0 :: mulP as b)) x = K.mul (K.add (castZ K a) (K.mul x (pev K as x))) (pev K b x)
    rw [pev_addL, pev_smul, pev_cons0, pev_mulP as b x]
    generalize castZ K a = A; generalize pev K as x = P; generalize pev K b x = Q; lib_ring

theorem pev_powP (l : List Int) (x : R) : ∀ k, pev K (powP l k) x = pw K (pev K l x) k
  | 0 => by show K.add (K.add K.one K.zero) (K.mul x K.zero) = K.one; lib_ring
  | k + 1 => by
    show pev K (mulP (powP l k) l) x = K.mul (pw K (pev K l x) k) (pev K l x)
    rw [pev_mulP, pev_powP l x k]

/-- **The expansion is correct:** evalE e x = Σ_i (toList e)_i x^i. -/
theorem eval_toList : ∀ (e : PE) (x : R), evalE K e x = pev K (toList e) x
  | .c n, x => by show castZ K n = K.add (castZ K n) (K.mul x K.zero); generalize castZ K n = C; lib_ring
  | .X, x => by
    show x = K.add (castZ K 0) (K.mul x (K.add (castZ K 1) (K.mul x K.zero)))
    show x = K.add K.zero (K.mul x (K.add (K.add K.one K.zero) (K.mul x K.zero))); lib_ring
  | .add a b, x => by
    show K.add (evalE K a x) (evalE K b x) = pev K (addL (toList a) (toList b)) x
    rw [pev_addL, eval_toList a x, eval_toList b x]
  | .mul a b, x => by
    show K.mul (evalE K a x) (evalE K b x) = pev K (mulP (toList a) (toList b)) x
    rw [pev_mulP, eval_toList a x, eval_toList b x]
  | .neg a, x => by
    show K.neg (evalE K a x) = pev K (smul (-1) (toList a)) x
    rw [pev_smul, eval_toList a x]
    show _ = K.mul (K.neg (K.add K.one K.zero)) _
    generalize pev K (toList a) x = P; lib_ring
  | .pow a k, x => by
    show pw K (evalE K a x) k = pev K (powP (toList a) k) x
    rw [pev_powP, eval_toList a x]

variable (O : ORing K) (h10 : K.one ≠ K.zero)

/-- **0 ≤ e(x) on [0, 1].** -/
theorem expr_unit (e : PE) (r : Nat) (h : allNN (elevN r (bern (toList e))) = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (evalE K e x) := by
  rw [eval_toList]; exact bern_unit_elev K O r _ h x hx hx1

include h10 in
/-- **0 ≤ e(x) on L/q ≤ x ≤ (L + s)/q.** -/
theorem expr_ivl (e : PE) (qn sn : Nat) (L : Int) (r : Nat)
    (h : allNN (elevN r (bern (ivl (toList e) (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))))) = true) (x : R)
    (hlo : O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))))
    (hhi : O.le K.zero (K.add (K.add (castZ K L) (castN K (sn + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))) :
    O.le K.zero (evalE K e x) := by
  rw [eval_toList]; exact bern_ivl K O h10 _ qn sn L r h x hlo hhi

include h10 in
/-- **0 ≤ e(x) on [0, 1] by bisection.** -/
theorem expr_sub (e : PE) (r k : Nat) (h : subOK (toList e) r k 0 1 = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (evalE K e x) := by
  rw [eval_toList]; exact sub_unit K O h10 _ r k h x hx hx1

include h10 in
/-- **0 < e(x) on [0, 1] by bisection with margin 1/(N + 1).** -/
theorem expr_pos_sub (e : PE) (N r k : Nat) (h : subOK (margin (toList e) N) r k 0 1 = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (evalE K e x) ∧ evalE K e x ≠ K.zero := by
  rw [eval_toList]; exact pos_sub K O h10 _ N r k h x hx hx1

end

/-- (10x − 3)²(3 + x)^10 + 1 -/
def ex1 : PE := .add (.mul (.pow (.add (.mul (.c 10) .X) (.c (-3))) 2) (.pow (.add (.c 3) .X) 10)) (.c 1)

/-- **Example: 0 ≤ (10x − 3)²(3 + x)^10 + 1 on [0, 1], stated as a ring expression** (bisection depth 10, one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le K.zero (K.add (K.mul (pw K (K.add (K.mul (castZ K 10) x) (castZ K (-3))) 2) (pw K (K.add (castZ K 3) x) 10)) (castZ K 1)) :=
  expr_sub K O h10 ex1 0 10 rfl x hx hx1

end LibPolyExpr

#print axioms LibPolyExpr.pev_cons0
#print axioms LibPolyExpr.pev_mulP
#print axioms LibPolyExpr.pev_powP
#print axioms LibPolyExpr.eval_toList
#print axioms LibPolyExpr.expr_unit
#print axioms LibPolyExpr.expr_ivl
#print axioms LibPolyExpr.expr_sub
#print axioms LibPolyExpr.expr_pos_sub
#print axioms LibPolyExpr.demo
