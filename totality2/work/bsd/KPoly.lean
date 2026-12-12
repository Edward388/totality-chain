/-
  bsd/KPoly.lean — BSD goal T39F-E1c-0 (first piece): the list polynomials QP of stmt/bsdf/Sha form a commutative
  ring up to equality of coefficients. CEq a b says that a and b have the same coefficient at every degree
  (trailing zeros do not count). padd, pscale, cons and pmul respect CEq, and pmul is right distributive,
  associative and commutative up to CEq. These are the polynomial laws under kadd and kmul (reduction modulo g is
  the next piece).
    ceq_refl, ceq_symm, ceq_trans, padd_congr, pscale_congr, cons_congr, pmul_congrL, pmul_congrR,
    pmul_padd, pmul_pscale, pmul_zcons, pmul_assoc, pmul_nil_r, pmul_cons_r, pmul_comm
  Lean 4 core plus annex/Contrib/Edward388/T39FE3 (coefficients, Yoonsu Lee, annex PR #20) and lib/RatField.
-/
import annex.Contrib.Edward388.T39FE3
import lib.RatField

namespace KPoly
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3

/-- Equal coefficients in every degree. -/
def CEq (a b : QP) : Prop := ∀ k, coef a k = coef b k

theorem ceq_refl (a : QP) : CEq a a := fun _ => rfl
theorem ceq_symm {a b : QP} (h : CEq a b) : CEq b a := fun k => (h k).symm
theorem ceq_trans {a b c : QP} (h1 : CEq a b) (h2 : CEq b c) : CEq a c := fun k => (h1 k).trans (h2 k)

theorem padd_congr {a a' b b' : QP} (ha : CEq a a') (hb : CEq b b') : CEq (padd a b) (padd a' b') := fun k => by
  rw [coef_padd, coef_padd, ha k, hb k]

theorem pscale_congr (x : Q) {a a' : QP} (ha : CEq a a') : CEq (pscale x a) (pscale x a') := fun k => by
  rw [coef_pscale, coef_pscale, ha k]

theorem cons_congr (x : Q) {a a' : QP} (ha : CEq a a') : CEq (x :: a) (x :: a')
  | 0 => rfl
  | k + 1 => ha k

/-! ## Scalar identities over ℚ -/

theorem r_zero_mul (x : Q) : mulQ zeroQ x = zeroQ := zero_mulQ x
theorem r1 (x y c : Q) : mulQ (addQ x y) c = addQ (mulQ x c) (mulQ y c) := by
  show ratR.mul (ratR.add x y) c = ratR.add (ratR.mul x c) (ratR.mul y c)
  lib_ring
theorem r2 (x y c A B : Q) : addQ (mulQ (addQ x y) c) (addQ A B) = addQ (addQ (mulQ x c) A) (addQ (mulQ y c) B) := by
  show ratR.add (ratR.mul (ratR.add x y) c) (ratR.add A B) = ratR.add (ratR.add (ratR.mul x c) A) (ratR.add (ratR.mul y c) B)
  lib_ring
theorem r3 (x y c : Q) : mulQ (mulQ x y) c = mulQ x (mulQ y c) := by
  show ratR.mul (ratR.mul x y) c = ratR.mul x (ratR.mul y c)
  lib_ring
theorem r4 (x y c A : Q) : addQ (mulQ (mulQ x y) c) (mulQ x A) = mulQ x (addQ (mulQ y c) A) := by
  show ratR.add (ratR.mul (ratR.mul x y) c) (ratR.mul x A) = ratR.mul x (ratR.add (ratR.mul y c) A)
  lib_ring
theorem r6 (c A : Q) : addQ (mulQ zeroQ c) A = A := by
  show ratR.add (ratR.mul ratR.zero c) A = A
  lib_ring
theorem r7 (x y : Q) : addQ (mulQ x y) zeroQ = addQ (mulQ y x) zeroQ := by
  show ratR.add (ratR.mul x y) ratR.zero = ratR.add (ratR.mul y x) ratR.zero
  lib_ring
theorem r8 (x y a b z : Q) : addQ (mulQ x b) (addQ (mulQ y a) z) = addQ (mulQ y a) (addQ (mulQ x b) z) := by
  show ratR.add (ratR.mul x b) (ratR.add (ratR.mul y a) z) = ratR.add (ratR.mul y a) (ratR.add (ratR.mul x b) z)
  lib_ring

/-! ## Products -/

theorem pmul_zero_ceq (b : QP) (a : QP) (h : ∀ j, coef a j = zeroQ) : CEq (pmul a b) [] := fun k => by
  rw [pmul_zeroL b a h k, coef_nil]

theorem nil_zero {a : QP} (h : CEq [] a) : ∀ j, coef a j = zeroQ := fun j => by rw [← h j, coef_nil]

theorem pmul_congrL (b : QP) : ∀ (a a' : QP), CEq a a' → CEq (pmul a b) (pmul a' b)
  | [], a', h => ceq_symm (pmul_zero_ceq b a' (nil_zero h))
  | x :: a, [], h => pmul_zero_ceq b (x :: a) (nil_zero (ceq_symm h))
  | x :: a, x' :: a', h => by
    have h0 : x = x' := h 0
    have ht : CEq a a' := fun k => h (k + 1)
    rw [pmul_cons, pmul_cons, h0]
    exact padd_congr (ceq_refl _) (cons_congr zeroQ (pmul_congrL b a a' ht))

theorem pmul_congrR {b b' : QP} (hb : CEq b b') : ∀ a : QP, CEq (pmul a b) (pmul a b')
  | [] => ceq_refl _
  | x :: a => by
    rw [pmul_cons, pmul_cons]
    exact padd_congr (pscale_congr x hb) (cons_congr zeroQ (pmul_congrR hb a))

/-- Right distributivity: (u + v)·c = u·c + v·c. -/
theorem pmul_padd (c : QP) : ∀ (u v : QP), CEq (pmul (padd u v) c) (padd (pmul u c) (pmul v c))
  | [], v => fun k => by
    show coef (pmul v c) k = coef (padd [] (pmul v c)) k
    rfl
  | x :: u, [] => fun k => by
    show coef (pmul (x :: u) c) k = coef (padd (pmul (x :: u) c) (pmul [] c)) k
    rw [coef_padd]
    show coef (pmul (x :: u) c) k = addQ (coef (pmul (x :: u) c) k) (coef [] k)
    rw [coef_nil, add_zeroQ]
  | x :: u, y :: v => fun k => by
    show coef (pmul (addQ x y :: padd u v) c) k = coef (padd (pmul (x :: u) c) (pmul (y :: v) c)) k
    cases k with
    | zero =>
      rw [coef_padd, coef_pmul_cons0, coef_pmul_cons0, coef_pmul_cons0]
      exact r1 x y (coef c 0)
    | succ k =>
      rw [coef_padd, coef_pmul_consS, coef_pmul_consS, coef_pmul_consS, pmul_padd c u v k, coef_padd]
      exact r2 x y _ _ _

/-- (x·b)·c = x·(b·c). -/
theorem pmul_pscale (x : Q) (c : QP) : ∀ b : QP, CEq (pmul (pscale x b) c) (pscale x (pmul b c))
  | [] => ceq_refl _
  | y :: b => fun k => by
    show coef (pmul (mulQ x y :: pscale x b) c) k = coef (pscale x (pmul (y :: b) c)) k
    cases k with
    | zero =>
      rw [coef_pscale, coef_pmul_cons0, coef_pmul_cons0]
      exact r3 x y (coef c 0)
    | succ k =>
      rw [coef_pscale, coef_pmul_consS, coef_pmul_consS, pmul_pscale x c b k, coef_pscale]
      exact r4 x y _ _

/-- (0 :: u)·c = 0 :: u·c. -/
theorem pmul_zcons (u c : QP) : CEq (pmul (zeroQ :: u) c) (zeroQ :: pmul u c)
  | 0 => by
    rw [coef_pmul_cons0]
    exact zero_mulQ _
  | k + 1 => by
    rw [coef_pmul_consS]
    exact r6 _ _

/-- **Associativity.** -/
theorem pmul_assoc (b c : QP) : ∀ a : QP, CEq (pmul (pmul a b) c) (pmul a (pmul b c))
  | [] => ceq_refl _
  | x :: a => by
    rw [pmul_cons, pmul_cons]
    refine ceq_trans (pmul_padd c _ _) (padd_congr (pmul_pscale x c b) ?_)
    exact ceq_trans (pmul_zcons _ c) (cons_congr zeroQ (pmul_assoc b c a))

theorem pmul_nil_r : ∀ a : QP, CEq (pmul a []) []
  | [] => ceq_refl _
  | x :: a => fun k => by
    rw [pmul_cons]
    show coef (padd [] (zeroQ :: pmul a [])) k = coef [] k
    cases k with
    | zero => rfl
    | succ k => exact pmul_nil_r a k

/-- a·(y :: b) = y·a + (0 :: a·b). -/
theorem pmul_cons_r (y : Q) (b : QP) : ∀ a : QP, CEq (pmul a (y :: b)) (padd (pscale y a) (zeroQ :: pmul a b))
  | [] => fun k => by
    show coef [] k = coef (padd [] [zeroQ]) k
    cases k with
    | zero => rfl
    | succ k => show coef [] k = coef [] k; rfl
  | x :: a => fun k => by
    show coef (padd (pscale x (y :: b)) (zeroQ :: pmul a (y :: b))) k
      = coef (padd (pscale y (x :: a)) (zeroQ :: pmul (x :: a) b)) k
    cases k with
    | zero =>
      show coef (padd (mulQ x y :: pscale x b) (zeroQ :: pmul a (y :: b))) 0
        = coef (padd (mulQ y x :: pscale y a) (zeroQ :: pmul (x :: a) b)) 0
      show addQ (mulQ x y) zeroQ = addQ (mulQ y x) zeroQ
      exact r7 x y
    | succ k =>
      show coef (padd (mulQ x y :: pscale x b) (zeroQ :: pmul a (y :: b))) (k + 1)
        = coef (padd (mulQ y x :: pscale y a) (zeroQ :: pmul (x :: a) b)) (k + 1)
      show coef (padd (pscale x b) (pmul a (y :: b))) k = coef (padd (pscale y a) (pmul (x :: a) b)) k
      rw [coef_padd, coef_padd, pmul_cons_r y b a k, pmul_cons, coef_padd, coef_padd, coef_pscale, coef_pscale]
      exact r8 x y _ _ _

/-- **Commutativity.** -/
theorem pmul_comm (b : QP) : ∀ a : QP, CEq (pmul a b) (pmul b a)
  | [] => ceq_symm (pmul_nil_r b)
  | x :: a => by
    rw [pmul_cons]
    exact ceq_trans (padd_congr (ceq_refl _) (cons_congr zeroQ (pmul_comm b a))) (ceq_symm (pmul_cons_r x a b))

end KPoly

#print axioms KPoly.ceq_trans
#print axioms KPoly.padd_congr
#print axioms KPoly.pscale_congr
#print axioms KPoly.cons_congr
#print axioms KPoly.pmul_congrL
#print axioms KPoly.pmul_congrR
#print axioms KPoly.pmul_padd
#print axioms KPoly.pmul_pscale
#print axioms KPoly.pmul_zcons
#print axioms KPoly.pmul_assoc
#print axioms KPoly.pmul_nil_r
#print axioms KPoly.pmul_cons_r
#print axioms KPoly.pmul_comm
