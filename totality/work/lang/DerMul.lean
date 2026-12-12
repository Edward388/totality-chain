/-
  lang/DerMul — values of derivatives of sums, products and shifts (LGL P2d-0, T4, separability of the norm).
  For the formal derivative (lang/HenselPoly.derivP) and the list operations of lib/Poly and lib/PolyComp, at any
  point x of a commutative ring:
      (p + q)'(x) = p'(x) + q'(x),   (c q)'(x) = c q'(x),
      (p q)'(x) = p'(x) q(x) + p(x) q'(x),                                                       (der_mulP)
      (p ∘ (a + y))'(x) = p'(a + x)   (composition with the shift [a, 1]).                      (der_shift)
    der_addP, der_mulC, der_mulP, der_shift
  Lean 4 core plus lang/HenselPoly and lib/PolyComp; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselPoly
import lib.PolyComp

namespace DerMul

open DetChain
open LibPoly (ev addP mulC mulP ev_addP ev_mulC ev_mulP ev_cons)
open LibPolyComp (compP ev_comp)
open HenselPoly (derivP ev_derivP_cons)

variable {R : Type} (K : CRing R)

theorem der_addP (x : R) : ∀ p q : List R,
    ev K (derivP K (addP K p q)) x = K.add (ev K (derivP K p) x) (ev K (derivP K q) x)
  | [], q => by
    show ev K (derivP K q) x = K.add K.zero (ev K (derivP K q) x)
    rw [K.zero_add]
  | a :: p, [] => by
    show ev K (derivP K (a :: p)) x = K.add (ev K (derivP K (a :: p)) x) K.zero
    rw [K.add_comm, K.zero_add]
  | a :: p, b :: q => by
    show ev K (derivP K (K.add a b :: addP K p q)) x = _
    rw [ev_derivP_cons, ev_derivP_cons, ev_derivP_cons, ev_addP, der_addP x p q]
    lib_ring

theorem der_mulC (x c : R) : ∀ q : List R, ev K (derivP K (mulC K c q)) x = K.mul c (ev K (derivP K q) x)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | a :: q => by
    show ev K (derivP K (K.mul c a :: mulC K c q)) x = _
    rw [ev_derivP_cons, ev_derivP_cons, ev_mulC, der_mulC x c q]
    lib_ring

/-- **the product rule** at a point. -/
theorem der_mulP (x : R) (q : List R) : ∀ p : List R,
    ev K (derivP K (mulP K p q)) x
      = K.add (K.mul (ev K (derivP K p) x) (ev K q x)) (K.mul (ev K p x) (ev K (derivP K q) x))
  | [] => by
    show K.zero = K.add (K.mul K.zero (ev K q x)) (K.mul K.zero (ev K (derivP K q) x))
    lib_ring
  | a :: p => by
    show ev K (derivP K (addP K (mulC K a q) (K.zero :: mulP K p q))) x = _
    rw [der_addP, der_mulC, ev_derivP_cons, ev_derivP_cons, ev_mulP, der_mulP x q p, ev_cons]
    lib_ring

/-- **the derivative of a shift**: (p ∘ [a, 1])'(x) = p'([a, 1](x)). -/
theorem der_shift (a x : R) : ∀ p : List R,
    ev K (derivP K (compP K [a, K.one] p)) x = ev K (derivP K p) (ev K [a, K.one] x)
  | [] => rfl
  | c :: p => by
    have e1 : ev K (derivP K [c]) x = K.zero := by
      show K.add K.zero (K.mul x K.zero) = K.zero
      lib_ring
    have e2 : ev K (derivP K [a, K.one]) x = K.one := by
      rw [ev_derivP_cons, ev_derivP_cons]
      show K.add (K.add K.one (K.mul x K.zero)) (K.mul x (K.add K.zero (K.mul x K.zero))) = K.one
      lib_ring
    show ev K (derivP K (addP K [c] (mulP K [a, K.one] (compP K [a, K.one] p)))) x = _
    rw [der_addP, e1, der_mulP, e2, der_shift a x p, ev_comp, ev_derivP_cons]
    lib_ring

end DerMul

#print axioms DerMul.der_addP
#print axioms DerMul.der_mulC
#print axioms DerMul.der_mulP
#print axioms DerMul.der_shift
