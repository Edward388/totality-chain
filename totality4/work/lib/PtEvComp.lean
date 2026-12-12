/-
  lib/PtEvComp.lean — T46 shared library: evaluation and composition on the polynomial ring Pt K of
  lib/PolyCRing fit together:
    evP_compT        (f ∘ q)(x) = f(q(x))
    compP_const      f ∘ c ≡ the constant f(c), coefficientwise
    compT_C_eq       compT (Cp c) f = Cp (evP c f)
    evP_derT_C       derivative of a constant evaluates to 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDer

namespace LibPtEvComp
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **(f ∘ q)(x) = f(q(x)).** -/
theorem evP_compT (x : R) (q f : Pt K) : evP K x (compT K q f) = evP K (evP K x q) f := by
  show evP K x (emb K (compP K q.1 f.1)) = _
  rw [evP_emb, ev_comp]; rfl

omit [DecidableEq R] in
/-- Composition with a constant is the constant value. -/
theorem compP_const (c : R) : ∀ f : List R, CEq K (compP K [c] f) [ev K f c]
  | [] => fun j => by
    cases j with
    | zero => rfl
    | succ j => rfl
  | a :: p => fun j => by
    rw [cf_compP_cons, cf_mulP_single, compP_const c p j]
    cases j with
    | zero => rfl
    | succ j => show K.add K.zero (K.mul c K.zero) = K.zero; lib_ring

theorem compT_C_eq (c : R) (f : Pt K) : compT K (Cp K c) f = Cp K (evP K c f) := by
  show emb K (compP K (emb K [c]).1 f.1) = emb K [ev K f.1 c]
  exact emb_ext K _ _ (fun j => (LibCompBridge.compP_inner K _ _ (cf_trim K [c]) f.1 j).trans
    (compP_const K c f.1 j))

theorem evP_derT_C (x c : R) : evP K x (derT K (Cp K c)) = K.zero := by
  rw [derT_C]; rfl

end LibPtEvComp

#print axioms LibPtEvComp.evP_compT
#print axioms LibPtEvComp.compP_const
#print axioms LibPtEvComp.compT_C_eq
#print axioms LibPtEvComp.evP_derT_C
