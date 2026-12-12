/-
  lib/PolyExpr3.lean — T46 shared library (G1888–G1889): integer polynomial expressions in three variables, their computable
  expansion to nested rows (P = Σ_i x^i B_i(y, z), B_i as LibPolyExpr2 rows), and the check of lib/BernTri on expressions.

    PE3                c n | X | Y | Z | add | mul | neg | pow
    evalE3 e x y z     the value in any commutative ring
    add3, scale3, mul3, neg3, pow3, toRows3     nested row arithmetic (computable)
    eval3_toRows3      evalE3 e x y z = pev3 (toRows3 e) x y z
    expr3_unit         triOK (toRows3 e) m mm r ⇒ 0 ≤ e(x, y, z) on [0, 1]³
    demo               (1 − x)(1 − y)(1 − z) + xyz ≥ 0 on [0, 1]³ (one `rfl`)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernTri
import lib.PolyExpr2

namespace LibPolyExpr3
open DetChain LibRing YMChain LibBernCheck LibBernBiv LibBernTri LibPolyExpr LibPolyExpr2

inductive PE3 where
  | c (n : Int)
  | X
  | Y
  | Z
  | add (a b : PE3)
  | mul (a b : PE3)
  | neg (a : PE3)
  | pow (a : PE3) (k : Nat)

def add3 : List (List (List Int)) → List (List (List Int)) → List (List (List Int))
  | [], Cs => Cs
  | B :: Bs, [] => B :: Bs
  | B :: Bs, C :: Cs => addR B C :: add3 Bs Cs

def scale3 (B : List (List Int)) : List (List (List Int)) → List (List (List Int))
  | [] => []
  | C :: Cs => mulR B C :: scale3 B Cs

def mul3 : List (List (List Int)) → List (List (List Int)) → List (List (List Int))
  | [], _ => []
  | B :: Bs, Cs => add3 (scale3 B Cs) ([] :: mul3 Bs Cs)

def pow3 (rows : List (List (List Int))) : Nat → List (List (List Int))
  | 0 => [[[1]]]
  | k + 1 => mul3 (pow3 rows k) rows

def neg3 : List (List (List Int)) → List (List (List Int))
  | [] => []
  | B :: Bs => negR B :: neg3 Bs

def toRows3 : PE3 → List (List (List Int))
  | .c n => [[[n]]]
  | .X => [[[0]], [[1]]]
  | .Y => [[[0], [1]]]
  | .Z => [[[0, 1]]]
  | .add a b => add3 (toRows3 a) (toRows3 b)
  | .mul a b => mul3 (toRows3 a) (toRows3 b)
  | .neg a => neg3 (toRows3 a)
  | .pow a k => pow3 (toRows3 a) k

section
variable {R : Type} (K : CRing R)

def evalE3 : PE3 → R → R → R → R
  | .c n, _, _, _ => castZ K n
  | .X, x, _, _ => x
  | .Y, _, y, _ => y
  | .Z, _, _, z => z
  | .add a b, x, y, z => K.add (evalE3 a x y z) (evalE3 b x y z)
  | .mul a b, x, y, z => K.mul (evalE3 a x y z) (evalE3 b x y z)
  | .neg a, x, y, z => K.neg (evalE3 a x y z)
  | .pow a k, x, y, z => pw K (evalE3 a x y z) k

theorem pev3_add3 : ∀ (Bs Cs : List (List (List Int))) (x y z : R),
    pev3 K (add3 Bs Cs) x y z = K.add (pev3 K Bs x y z) (pev3 K Cs x y z)
  | [], Cs, x, y, z => by show pev3 K Cs x y z = K.add K.zero _; lib_ring
  | B :: Bs, [], x, y, z => by
    show pev3 K (B :: Bs) x y z = K.add (pev3 K (B :: Bs) x y z) K.zero
    generalize pev3 K (B :: Bs) x y z = P; lib_ring
  | B :: Bs, C :: Cs, x, y, z => by
    show K.add (pev2 K (addR B C) y z) (K.mul x (pev3 K (add3 Bs Cs) x y z))
      = K.add (K.add (pev2 K B y z) (K.mul x (pev3 K Bs x y z))) (K.add (pev2 K C y z) (K.mul x (pev3 K Cs x y z)))
    rw [pev2_addR, pev3_add3 Bs Cs x y z]
    generalize pev2 K B y z = a; generalize pev2 K C y z = b; generalize pev3 K Bs x y z = c
    generalize pev3 K Cs x y z = d; lib_ring

theorem pev3_scale3 (B : List (List Int)) : ∀ (Cs : List (List (List Int))) (x y z : R),
    pev3 K (scale3 B Cs) x y z = K.mul (pev2 K B y z) (pev3 K Cs x y z)
  | [], _, _, _ => by show K.zero = K.mul _ K.zero; lib_ring
  | C :: Cs, x, y, z => by
    show K.add (pev2 K (mulR B C) y z) (K.mul x (pev3 K (scale3 B Cs) x y z))
      = K.mul (pev2 K B y z) (K.add (pev2 K C y z) (K.mul x (pev3 K Cs x y z)))
    rw [pev2_mulR, pev3_scale3 B Cs x y z]
    generalize pev2 K B y z = a; generalize pev2 K C y z = b; generalize pev3 K Cs x y z = d; lib_ring

theorem pev3_mul3 : ∀ (Bs Cs : List (List (List Int))) (x y z : R),
    pev3 K (mul3 Bs Cs) x y z = K.mul (pev3 K Bs x y z) (pev3 K Cs x y z)
  | [], _, _, _, _ => by show K.zero = K.mul K.zero _; lib_ring
  | B :: Bs, Cs, x, y, z => by
    show pev3 K (add3 (scale3 B Cs) ([] :: mul3 Bs Cs)) x y z
      = K.mul (K.add (pev2 K B y z) (K.mul x (pev3 K Bs x y z))) (pev3 K Cs x y z)
    rw [pev3_add3, pev3_scale3]
    show K.add _ (K.add K.zero (K.mul x (pev3 K (mul3 Bs Cs) x y z))) = _
    rw [pev3_mul3 Bs Cs x y z]
    generalize pev2 K B y z = a; generalize pev3 K Bs x y z = c; generalize pev3 K Cs x y z = d; lib_ring

theorem pev3_pow3 (rows : List (List (List Int))) (x y z : R) : ∀ k, pev3 K (pow3 rows k) x y z = pw K (pev3 K rows x y z) k
  | 0 => by
    show K.add (K.add (K.add (castZ K 1) (K.mul z K.zero)) (K.mul y K.zero)) (K.mul x K.zero) = K.one
    show K.add (K.add (K.add (K.add K.one K.zero) (K.mul z K.zero)) (K.mul y K.zero)) (K.mul x K.zero) = K.one; lib_ring
  | k + 1 => by
    show pev3 K (mul3 (pow3 rows k) rows) x y z = K.mul (pw K (pev3 K rows x y z) k) (pev3 K rows x y z)
    rw [pev3_mul3, pev3_pow3 rows x y z k]

theorem pev3_neg3 : ∀ (Bs : List (List (List Int))) (x y z : R), pev3 K (neg3 Bs) x y z = K.neg (pev3 K Bs x y z)
  | [], _, _, _ => by show K.zero = K.neg K.zero; lib_ring
  | B :: Bs, x, y, z => by
    show K.add (pev2 K (negR B) y z) (K.mul x (pev3 K (neg3 Bs) x y z)) = K.neg (K.add (pev2 K B y z) (K.mul x (pev3 K Bs x y z)))
    rw [pev2_negR, pev3_neg3 Bs x y z]
    generalize pev2 K B y z = a; generalize pev3 K Bs x y z = c; lib_ring

/-- **The expansion is correct:** evalE3 e x y z = pev3 (toRows3 e) x y z. -/
theorem eval3_toRows3 : ∀ (e : PE3) (x y z : R), evalE3 K e x y z = pev3 K (toRows3 e) x y z
  | .c n, x, y, z => by
    show castZ K n = K.add (K.add (K.add (castZ K n) (K.mul z K.zero)) (K.mul y K.zero)) (K.mul x K.zero)
    generalize castZ K n = C; lib_ring
  | .X, x, y, z => by
    show x = K.add (K.add (K.add (castZ K 0) (K.mul z K.zero)) (K.mul y K.zero))
      (K.mul x (K.add (K.add (K.add (castZ K 1) (K.mul z K.zero)) (K.mul y K.zero)) (K.mul x K.zero)))
    show x = K.add (K.add (K.add K.zero (K.mul z K.zero)) (K.mul y K.zero))
      (K.mul x (K.add (K.add (K.add (K.add K.one K.zero) (K.mul z K.zero)) (K.mul y K.zero)) (K.mul x K.zero)))
    lib_ring
  | .Y, x, y, z => by
    show y = K.add (K.add (K.add (castZ K 0) (K.mul z K.zero))
      (K.mul y (K.add (K.add (castZ K 1) (K.mul z K.zero)) (K.mul y K.zero)))) (K.mul x K.zero)
    show y = K.add (K.add (K.add K.zero (K.mul z K.zero))
      (K.mul y (K.add (K.add (K.add K.one K.zero) (K.mul z K.zero)) (K.mul y K.zero)))) (K.mul x K.zero)
    lib_ring
  | .Z, x, y, z => by
    show z = K.add (K.add (K.add (castZ K 0) (K.mul z (K.add (castZ K 1) (K.mul z K.zero)))) (K.mul y K.zero)) (K.mul x K.zero)
    show z = K.add (K.add (K.add K.zero (K.mul z (K.add (K.add K.one K.zero) (K.mul z K.zero)))) (K.mul y K.zero)) (K.mul x K.zero)
    lib_ring
  | .add a b, x, y, z => by
    show K.add (evalE3 K a x y z) (evalE3 K b x y z) = pev3 K (add3 (toRows3 a) (toRows3 b)) x y z
    rw [pev3_add3, eval3_toRows3 a x y z, eval3_toRows3 b x y z]
  | .mul a b, x, y, z => by
    show K.mul (evalE3 K a x y z) (evalE3 K b x y z) = pev3 K (mul3 (toRows3 a) (toRows3 b)) x y z
    rw [pev3_mul3, eval3_toRows3 a x y z, eval3_toRows3 b x y z]
  | .neg a, x, y, z => by
    show K.neg (evalE3 K a x y z) = pev3 K (neg3 (toRows3 a)) x y z
    rw [pev3_neg3, eval3_toRows3 a x y z]
  | .pow a k, x, y, z => by
    show pw K (evalE3 K a x y z) k = pev3 K (pow3 (toRows3 a) k) x y z
    rw [pev3_pow3, eval3_toRows3 a x y z]

variable (O : ORing K)

/-- **0 ≤ e(x, y, z) on [0, 1]³.** -/
theorem expr3_unit (e : PE3) (m mm r : Nat) (h : triOK (toRows3 e) m mm r = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) : O.le K.zero (evalE3 K e x y z) := by
  rw [eval3_toRows3]; exact tri_sound K O _ m mm r h x y z hx hx1 hy hy1 hz hz1

end

/-- (1 − x)(1 − y)(1 − z) + xyz -/
def ex3 : PE3 := .add (.mul (.mul (.add (.c 1) (.neg .X)) (.add (.c 1) (.neg .Y))) (.add (.c 1) (.neg .Z))) (.mul (.mul .X .Y) .Z)

/-- **Example (G1889): 0 ≤ (1 − x)(1 − y)(1 − z) + xyz on [0, 1]³**, as a ring expression (one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    O.le K.zero (K.add (K.mul (K.mul (K.add (castZ K 1) (K.neg x)) (K.add (castZ K 1) (K.neg y))) (K.add (castZ K 1) (K.neg z)))
      (K.mul (K.mul x y) z)) :=
  expr3_unit K O ex3 1 1 0 rfl x y z hx hx1 hy hy1 hz hz1

end LibPolyExpr3

#print axioms LibPolyExpr3.pev3_add3
#print axioms LibPolyExpr3.pev3_scale3
#print axioms LibPolyExpr3.pev3_mul3
#print axioms LibPolyExpr3.pev3_pow3
#print axioms LibPolyExpr3.pev3_neg3
#print axioms LibPolyExpr3.eval3_toRows3
#print axioms LibPolyExpr3.expr3_unit
#print axioms LibPolyExpr3.demo
