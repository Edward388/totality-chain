/-
  lib/PolyEv.lean — T46 shared library: evaluation at a point is a ring homomorphism from the polynomial
  ring of lib/PolyCRing to the coefficient ring:
    evP x a          a(x)
    evP_add, evP_mul, evP_neg, evP_zero, evP_one, evP_emb
    Xp, Cp           the elements x and c of R[x];  evP_X, evP_C
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyCRing
import lib.ResCoprimeDemo

namespace LibPolyEv
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Evaluation at x. -/
def evP (x : R) (a : Pt K) : R := ev K a.1 x

theorem evP_emb (x : R) (a : List R) : evP K x (emb K a) = ev K a x :=
  LibResCoprimeDemo.ev_ceq K _ _ (cf_trim K a) x

theorem evP_add (x : R) (a b : Pt K) : evP K x ((polyR K).add a b) = K.add (evP K x a) (evP K x b) := by
  show evP K x (emb K (addP K a.1 b.1)) = _
  rw [evP_emb, ev_addP]; rfl

theorem evP_mul (x : R) (a b : Pt K) : evP K x ((polyR K).mul a b) = K.mul (evP K x a) (evP K x b) := by
  show evP K x (emb K (mulP K a.1 b.1)) = _
  rw [evP_emb, ev_mulP]; rfl

theorem evP_neg (x : R) (a : Pt K) : evP K x ((polyR K).neg a) = K.neg (evP K x a) := by
  show evP K x (emb K (mulC K (K.neg K.one) a.1)) = _
  rw [evP_emb, ev_mulC]; show K.mul (K.neg K.one) (ev K a.1 x) = K.neg (ev K a.1 x); lib_ring

theorem evP_zero (x : R) : evP K x (polyR K).zero = K.zero := rfl

theorem evP_one (x : R) : evP K x (polyR K).one = K.one := by
  show evP K x (emb K [K.one]) = _
  rw [evP_emb]; show K.add K.one (K.mul x K.zero) = K.one; lib_ring

/-- The variable x and the constants of R[x]. -/
def Xp : Pt K := emb K [K.zero, K.one]
def Cp (c : R) : Pt K := emb K [c]

theorem evP_X (x : R) : evP K x (Xp K) = x := by
  show evP K x (emb K [K.zero, K.one]) = x
  rw [evP_emb]; show K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero))) = x; lib_ring

theorem evP_C (x c : R) : evP K x (Cp K c) = c := by
  show evP K x (emb K [c]) = c
  rw [evP_emb]; show K.add c (K.mul x K.zero) = c; lib_ring

end LibPolyEv

#print axioms LibPolyEv.evP_emb
#print axioms LibPolyEv.evP_add
#print axioms LibPolyEv.evP_mul
#print axioms LibPolyEv.evP_neg
#print axioms LibPolyEv.evP_zero
#print axioms LibPolyEv.evP_one
#print axioms LibPolyEv.evP_X
#print axioms LibPolyEv.evP_C
