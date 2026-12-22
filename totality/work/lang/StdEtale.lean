/-
  lang/StdEtale — LGL Shimura step, piece E1 (LANGLANDS_MAP "Shimura step attack plan"): the standard étale
  condition for R[x]/(f) as a coefficient-level certificate. f' is the formal derivative (derP), and an étale
  certificate is a pair of polynomials a, b with a f + b f' = 1 as coefficient lists (Cert, via CoefEq: all
  coefficients of the difference vanish). At every root x of f the value f'(x) is then a unit with inverse b(x)
  (deriv_unit: the Jacobian of R[x]/(f) is invertible at every point), so f has no double root unless 1 = 0
  (no_double_root).
    derP, negP, ev_negP, ev_allZ, CoefEq, ev_coefEq, Cert, ev_one, deriv_unit, no_double_root
  Lean 4 core plus lib/Poly; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import lib.RingTac

namespace StdEtale

open DetChain LibRing LibPoly

section
variable {R : Type} (K : CRing R)

/-- the formal derivative: (c + x p)' = p + x p'. -/
def derP : List R → List R
  | [] => []
  | _ :: p => addP K p (K.zero :: derP p)

/-- −p. -/
def negP (p : List R) : List R := p.map K.neg

theorem ev_negP (x : R) : ∀ p : List R, ev K (negP K p) x = K.neg (ev K p x)
  | [] => by
    show K.zero = K.neg K.zero
    lib_ring
  | c :: p => by
    show K.add (K.neg c) (K.mul x (ev K (negP K p) x)) = K.neg (K.add c (K.mul x (ev K p x)))
    rw [ev_negP x p]
    lib_ring

theorem ev_allZ (x : R) : ∀ p : List R, AllZ K p → ev K p x = K.zero
  | [], _ => rfl
  | c :: p, h => by
    show K.add c (K.mul x (ev K p x)) = K.zero
    rw [h.1, ev_allZ x p h.2]
    lib_ring

/-- p and q have equal coefficients (all coefficients of p − q vanish). -/
def CoefEq (p q : List R) : Prop := AllZ K (addP K p (negP K q))

theorem ev_coefEq (x : R) (p q : List R) (h : CoefEq K p q) : ev K p x = ev K q x := by
  have e := ev_allZ K x _ h
  rw [ev_addP K x p (negP K q), ev_negP K x q] at e
  have e2 : ev K p x = K.add (K.add (ev K p x) (K.neg (ev K q x))) (ev K q x) := by lib_ring
  rw [e2, e]
  lib_ring

/-- **an étale certificate for f: a f + b f' = 1 as coefficient lists.** -/
def Cert (f a b : List R) : Prop := CoefEq K (addP K (mulP K a f) (mulP K b (derP K f))) [K.one]

theorem ev_one (x : R) : ev K [K.one] x = K.one := by
  show K.add K.one (K.mul x K.zero) = K.one
  lib_ring

/-- **at a root of f the derivative is a unit, with inverse b(x).** -/
theorem deriv_unit (f a b : List R) (h : Cert K f a b) (x : R) (h0 : ev K f x = K.zero) :
    K.mul (ev K b x) (ev K (derP K f) x) = K.one := by
  have e := ev_coefEq K x _ _ h
  rw [ev_addP K x (mulP K a f) (mulP K b (derP K f)), ev_mulP K x a f, ev_mulP K x b (derP K f), h0,
    ev_one K x] at e
  rw [← e]
  lib_ring

/-- **no double roots: f(x) = f'(x) = 0 forces 1 = 0.** -/
theorem no_double_root (f a b : List R) (h : Cert K f a b) (x : R) (h0 : ev K f x = K.zero)
    (h1 : ev K (derP K f) x = K.zero) : K.one = K.zero := by
  rw [← deriv_unit K f a b h x h0, h1]
  lib_ring

end

end StdEtale

#print axioms StdEtale.derP
#print axioms StdEtale.negP
#print axioms StdEtale.ev_negP
#print axioms StdEtale.ev_allZ
#print axioms StdEtale.CoefEq
#print axioms StdEtale.ev_coefEq
#print axioms StdEtale.Cert
#print axioms StdEtale.ev_one
#print axioms StdEtale.deriv_unit
#print axioms StdEtale.no_double_root
