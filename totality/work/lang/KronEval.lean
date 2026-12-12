/-
  lang/KronEval — values of integer polynomials in the ZP form of lang/NumField (Kronecker's factorisation, step
  K5a: a monic factor g of f has g(x) | f(x) at every integer x). LibPoly.ev over LibInt.intR:
    ev_addZ, ev_scZ, ev_mulZ     evaluation is additive, scalar and multiplicative on addZ, scZ, mulZ
    ev_zero_cf                   all coefficients 0 ⇒ value 0
    ev_peq                       PEq p q ⇒ p(x) = q(x)  (lists equal up to trailing zeros)
    val_dvd                      PEq (g h) f ⇒ f(x) = g(x) h(x)
  Lean 4 core plus lang/NumField, lib/Poly and lib/IntRing; proofs by hand (lib_ring), no axioms.
-/
import lang.NumField
import lib.Poly
import lib.IntRing
import lib.RingTac

namespace KronEval

open NumField (ZP cf PEq addZ scZ mulZ)
open LibPoly (ev)
open LibInt (intR)

theorem ev_addZ (x : Int) : ∀ p q : ZP, ev intR (addZ p q) x = intR.add (ev intR p x) (ev intR q x)
  | [], q => by
    show ev intR q x = intR.add intR.zero (ev intR q x)
    exact (intR.zero_add _).symm
  | a :: p, [] => by
    show ev intR (a :: p) x = intR.add (ev intR (a :: p) x) intR.zero
    lib_ring
  | a :: p, b :: q => by
    show intR.add (intR.add a b) (intR.mul x (ev intR (addZ p q) x))
      = intR.add (intR.add a (intR.mul x (ev intR p x))) (intR.add b (intR.mul x (ev intR q x)))
    rw [ev_addZ x p q]
    lib_ring

theorem ev_scZ (c x : Int) : ∀ p : ZP, ev intR (scZ c p) x = intR.mul c (ev intR p x)
  | [] => by
    show intR.zero = intR.mul c intR.zero
    lib_ring
  | a :: p => by
    show intR.add (intR.mul c a) (intR.mul x (ev intR (scZ c p) x)) = intR.mul c (intR.add a (intR.mul x (ev intR p x)))
    rw [ev_scZ c x p]
    lib_ring

theorem ev_mulZ (x : Int) (q : ZP) : ∀ p : ZP, ev intR (mulZ p q) x = intR.mul (ev intR p x) (ev intR q x)
  | [] => by
    show intR.zero = intR.mul intR.zero (ev intR q x)
    lib_ring
  | a :: p => by
    show ev intR (addZ (scZ a q) (0 :: mulZ p q)) x = intR.mul (intR.add a (intR.mul x (ev intR p x))) (ev intR q x)
    rw [ev_addZ, ev_scZ]
    show intR.add (intR.mul a (ev intR q x)) (intR.add intR.zero (intR.mul x (ev intR (mulZ p q) x))) = _
    rw [ev_mulZ x q p]
    lib_ring

theorem ev_zero_cf (x : Int) : ∀ p : ZP, (∀ i, cf p i = 0) → ev intR p x = intR.zero
  | [], _ => rfl
  | a :: p, h => by
    have h0 : a = 0 := h 0
    have h1 : ev intR p x = intR.zero := ev_zero_cf x p (fun i => h (i + 1))
    show intR.add a (intR.mul x (ev intR p x)) = intR.zero
    rw [h1]
    have e : intR.add a (intR.mul x intR.zero) = a := by lib_ring
    exact e.trans h0

/-- **equal polynomials have equal values**. -/
theorem ev_peq (x : Int) (p : ZP) : ∀ q : ZP, PEq p q → ev intR p x = ev intR q x := by
  induction p with
  | nil =>
    intro q h
    exact (ev_zero_cf x q (fun i => (h i).symm)).symm
  | cons a p ih =>
    intro q h
    cases q with
    | nil => exact ev_zero_cf x (a :: p) h
    | cons b q =>
      have h0 : a = b := h 0
      have h1 : ev intR p x = ev intR q x := ih q (fun i => h (i + 1))
      show intR.add a (intR.mul x (ev intR p x)) = intR.add b (intR.mul x (ev intR q x))
      rw [h0, h1]

/-- **values of a factorisation**: g h = f ⇒ f(x) = g(x) h(x). -/
theorem val_dvd (g h f : ZP) (e : PEq (mulZ g h) f) (x : Int) :
    ev intR f x = intR.mul (ev intR g x) (ev intR h x) :=
  (ev_peq x (mulZ g h) f e).symm.trans (ev_mulZ x h g)

end KronEval

#print axioms KronEval.ev_addZ
#print axioms KronEval.ev_scZ
#print axioms KronEval.ev_mulZ
#print axioms KronEval.ev_zero_cf
#print axioms KronEval.ev_peq
#print axioms KronEval.val_dvd
