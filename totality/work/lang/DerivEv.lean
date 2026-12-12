/-
  lang/DerivEv — values of the formal derivative (LGL P2d-0, T4, splitting ring). For the derivative
  (c + x p)' = p + x p' (lang/HenselPoly.derivP) and lists over a commutative ring:
      (p + q)'(x) = p'(x) + q'(x),   (c p)'(x) = c p'(x),   Ext p q ⇒ p'(x) = q'(x),
      ((x − r) q)'(x) = q(x) + (x − r) q'(x)                                                   (der_lin)
  so at a root b of q: ((x − r) q)'(b) = (b − r) q'(b), the step from G'(θ_k) to the factors θ_k − θ_i.
    der_nil, der_add, der_scal, der_ext, der_lin
  Lean 4 core plus lang/HenselPoly, lang/LinFacM, lang/RootScale; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselPoly
import lang.LinFacM
import lang.RootScale

namespace DerivEv

open DetChain (CRing)
open LibPoly (ev)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal)
open HenselPoly (derivP ev_derivP_cons)
open RootScale (ev_addR ev_scal ev_nilE)
open LinFacM (lin)

variable {R : Type} (K : CRing R)

theorem der_nil (x : R) : ∀ q : List R, Ext K [] q → ev K (derivP K q) x = K.zero
  | [], _ => rfl
  | c :: q, h => by
    rw [ev_derivP_cons, ← ev_nilE K x q (fun i => h (i + 1)), der_nil x q (fun i => h (i + 1))]
    show K.add K.zero (K.mul x K.zero) = K.zero
    lib_ring

theorem der_add (x : R) : ∀ p q : List R,
    ev K (derivP K (addR K p q)) x = K.add (ev K (derivP K p) x) (ev K (derivP K q) x)
  | [], q => by
    show ev K (derivP K q) x = K.add K.zero (ev K (derivP K q) x)
    rw [K.zero_add]
  | a :: p, [] => by
    show ev K (derivP K (a :: p)) x = K.add (ev K (derivP K (a :: p)) x) K.zero
    rw [K.add_comm, K.zero_add]
  | a :: p, b :: q => by
    show ev K (derivP K (K.add a b :: addR K p q)) x = _
    rw [ev_derivP_cons, ev_derivP_cons, ev_derivP_cons, ev_addR, der_add x p q]
    lib_ring

theorem der_scal (x c : R) : ∀ p : List R, ev K (derivP K (scal K c p)) x = K.mul c (ev K (derivP K p) x)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | a :: p => by
    show ev K (derivP K (K.mul c a :: scal K c p)) x = _
    rw [ev_derivP_cons, ev_derivP_cons, ev_scal, der_scal x c p]
    lib_ring

theorem der_ext (x : R) : ∀ p q : List R, Ext K p q → ev K (derivP K p) x = ev K (derivP K q) x
  | [], q, h => (der_nil K x q h).symm
  | a :: p, [], h => der_nil K x (a :: p) (fun i => (h i).symm)
  | a :: p, b :: q, h => by
    rw [ev_derivP_cons, ev_derivP_cons, der_ext x p q (fun i => h (i + 1)),
      RootScale.ev_ext K x p q (fun i => h (i + 1))]

/-- **((x − r) q)' = q + (x − r) q'** at any point. -/
theorem der_lin (x r : R) (q : List R) :
    ev K (derivP K (lin K r q)) x = K.add (ev K q x) (K.mul (K.add x (K.neg r)) (ev K (derivP K q) x)) := by
  show ev K (derivP K (addR K (K.zero :: q) (scal K (K.neg r) q))) x = _
  rw [der_add, der_scal, ev_derivP_cons]
  lib_ring

end DerivEv

#print axioms DerivEv.der_nil
#print axioms DerivEv.der_add
#print axioms DerivEv.der_scal
#print axioms DerivEv.der_ext
#print axioms DerivEv.der_lin
