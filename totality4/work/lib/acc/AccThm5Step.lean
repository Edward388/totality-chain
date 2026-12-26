/-
  lib/acc/AccThm5Step.lean — T46 shared library, P vs NP cell 5' (round 580, Yu ladder Y3a). The two inductive steps of
  Yu's Theorem 5 (arXiv 2510.01300 v2) as pure ring algebra. In a commutative ring with maps E (eliminate x) and D
  (divide by x) satisfying the product rules, D X = 1, E X = 0, X X = 0, f = E f + X D f and 3 = 0, write the linear
  form as u = e + X with E e = e, D e = 0.
    step1: if f u = 0 and D f = g e then f = (-g) u^2.
    step2a: if f u^2 = 0 then (2 E f + D f e) e = 0.
    step2b: if 2 E f + D f e = g e^2 then f = u (D f - g (e - X)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac
namespace LibAccThm5Step
set_option autoImplicit false
open DetChain

variable {T : Type} (A : CRing T) (E D : T → T)
  (E_add : ∀ f g, E (A.add f g) = A.add (E f) (E g)) (D_add : ∀ f g, D (A.add f g) = A.add (D f) (D g))
  (E_mul : ∀ f g, E (A.mul f g) = A.mul (E f) (E g))
  (D_mul : ∀ f g, D (A.mul f g) = A.add (A.mul (D f) (E g)) (A.mul (D g) (E f)))
  (D_zero : D A.zero = A.zero)
  (X e : T) (Ee : E e = e) (De : D e = A.zero) (EX : E X = A.zero) (DX : D X = A.one) (XX : A.mul X X = A.zero)
  (spl : ∀ f, f = A.add (E f) (A.mul X (D f))) (three : ∀ t, A.add t (A.add t t) = A.zero)

include D_add E_add D_mul D_zero Ee De EX DX in
theorem du_eq (f : T) (h : A.mul f (A.add e X) = A.zero) : A.add (A.mul (D f) e) (E f) = A.zero := by
  have q := congrArg D h
  rw [D_mul, E_add, D_add, Ee, EX, De, DX, D_zero] at q
  have r : A.add (A.mul (D f) e) (E f) = A.add (A.mul (D f) (A.add e A.zero)) (A.mul (A.add A.zero A.one) (E f)) := by lib_ring
  rw [r, q]

include D_add E_add D_mul D_zero Ee De EX DX XX spl three in
/-- **Theorem 5 (1) step.** -/
theorem step1 (f g : T) (h : A.mul f (A.add e X) = A.zero) (hg : D f = A.mul g e) :
    f = A.mul (A.neg g) (A.mul (A.add e X) (A.add e X)) := by
  have q := du_eq A E D E_add D_add D_mul D_zero X e Ee De EX DX f h
  rw [hg] at q
  have hE : E f = A.neg (A.mul (A.mul g e) e) := by
    have r : E f = A.add (A.add (A.mul (A.mul g e) e) (E f)) (A.neg (A.mul (A.mul g e) e)) := by lib_ring
    rw [q] at r; exact r.trans (A.zero_add _)
  have s := spl f
  rw [hE, hg] at s
  rw [s]
  have r : A.mul (A.neg g) (A.mul (A.add e X) (A.add e X))
      = A.add (A.add (A.neg (A.mul (A.mul g e) e)) (A.mul X (A.mul g e)))
          (A.add (A.neg (A.mul g (A.mul X X))) (A.neg (A.add (A.mul X (A.mul g e)) (A.add (A.mul X (A.mul g e)) (A.mul X (A.mul g e)))))) := by
    lib_ring
  rw [r, XX, three]
  have z : A.add (A.neg (A.mul g A.zero)) (A.neg A.zero) = A.zero := by lib_ring
  rw [z]; lib_ring

include D_add E_add E_mul D_mul D_zero Ee De EX DX in
/-- **Theorem 5 (2), first half.** -/
theorem step2a (f : T) (h : A.mul f (A.mul (A.add e X) (A.add e X)) = A.zero) :
    A.mul (A.add (A.add (E f) (E f)) (A.mul (D f) e)) e = A.zero := by
  have q := congrArg D h
  rw [D_mul, E_mul, D_mul, E_add, D_add, Ee, EX, De, DX, D_zero] at q
  have r : A.mul (A.add (A.add (E f) (E f)) (A.mul (D f) e)) e
      = A.add (A.mul (D f) (A.mul (A.add e A.zero) (A.add e A.zero)))
          (A.mul (A.add (A.mul (A.add A.zero A.one) (A.add e A.zero)) (A.mul (A.add A.zero A.one) (A.add e A.zero))) (E f)) := by
    lib_ring
  rw [r, q]

include XX spl three in
/-- **Theorem 5 (2), second half.** -/
theorem step2b (f g : T) (hg : A.add (A.add (E f) (E f)) (A.mul (D f) e) = A.mul g (A.mul e e)) :
    f = A.mul (A.add e X) (A.add (D f) (A.mul (A.neg g) (A.add e (A.neg X)))) := by
  have hE : E f = A.add (A.mul (D f) e) (A.neg (A.mul g (A.mul e e))) := by
    have r : E f = A.add (A.add (A.neg (A.add (A.add (E f) (E f)) (A.mul (D f) e))) (A.mul (D f) e)) (A.add (E f) (A.add (E f) (E f))) := by
      lib_ring
    rw [hg, three] at r
    rw [r]; lib_ring
  have s := spl f
  rw [hE] at s
  refine s.trans ?_
  have r : A.mul (A.add e X) (A.add (D f) (A.mul (A.neg g) (A.add e (A.neg X))))
      = A.add (A.add (A.add (A.mul (D f) e) (A.neg (A.mul g (A.mul e e)))) (A.mul X (D f))) (A.mul g (A.mul X X)) := by
    lib_ring
  rw [r, XX]; lib_ring

end LibAccThm5Step

#print axioms LibAccThm5Step.du_eq
#print axioms LibAccThm5Step.step1
#print axioms LibAccThm5Step.step2a
#print axioms LibAccThm5Step.step2b
