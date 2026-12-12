/-
  lib/PtDer.lean — T46 shared library: the formal derivative on the polynomial ring Pt K of lib/PolyCRing:
    derT f               f', in normal form
    derT_emb             derT (emb f) = emb (der f)
    derT_add, derT_neg, derT_zero     additive
    derT_mul             Leibniz rule (f g)' = f' g + f g'
    derT_X, derT_C, derT_one          x' = 1, c' = 0
    derT_comp            chain rule (f ∘ q)' = (f' ∘ q) q'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtComp
import lib.CompDer

namespace LibPtDer
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing LibPolyComp LibCompLaws
  LibCfRing LibPolyEv LibPtComp LibPolyDer LibDerMul LibCompDer

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- The derivative in normal form. -/
def derT (f : Pt K) : Pt K := emb K (der K f.1)

omit [DecidableEq R] in
theorem der_ceq (p p' : List R) (h : CEq K p p') : CEq K (der K p) (der K p') := fun j => by
  rw [cf_der, cf_der, h (j + 1)]

theorem derT_emb (f : List R) : derT K (emb K f) = emb K (der K f) :=
  emb_ext K _ _ (der_ceq K _ _ (cf_trim K f))

theorem derT_add (f g : Pt K) : derT K ((polyR K).add f g) = (polyR K).add (derT K f) (derT K g) := by
  show derT K (emb K (addP K f.1 g.1)) = (polyR K).add (emb K (der K f.1)) (emb K (der K g.1))
  rw [derT_emb, ← emb_add]
  exact emb_ext K _ _ (LibDerTaylor.der_addP K f.1 g.1)

theorem derT_neg (f : Pt K) : derT K ((polyR K).neg f) = (polyR K).neg (derT K f) := by
  show derT K (emb K (mulC K (K.neg K.one) f.1)) = (polyR K).neg (emb K (der K f.1))
  rw [derT_emb, ← emb_neg]
  exact emb_ext K _ _ (fun j => by
    rw [cf_der, cf_mulC, cf_mulC, cf_der]; lib_ring)

theorem derT_zero : derT K (polyR K).zero = (polyR K).zero := rfl

/-- **Leibniz rule.** -/
theorem derT_mul (f g : Pt K) :
    derT K ((polyR K).mul f g) = (polyR K).add ((polyR K).mul (derT K f) g) ((polyR K).mul f (derT K g)) := by
  show derT K (emb K (mulP K f.1 g.1))
    = emb K (addP K (emb K (mulP K (emb K (der K f.1)).1 g.1)).1 (emb K (mulP K f.1 (emb K (der K g.1)).1)).1)
  rw [derT_emb]
  exact emb_ext K _ _ (fun j => by
    rw [der_mulP K f.1 g.1 j, cf_addP, cf_addP, val_emb, val_emb,
      cf_mulP_congr K _ (der K f.1) g.1 g.1 (val_emb K _) (fun _ => rfl),
      cf_mulP_congr K f.1 f.1 _ (der K g.1) (fun _ => rfl) (val_emb K _)])

theorem derT_X : derT K (Xp K) = (polyR K).one := by
  show derT K (emb K [K.zero, K.one]) = emb K [K.one]
  rw [derT_emb]
  exact emb_ext K _ _ (fun j => by
    cases j with
    | zero => show K.mul (K.add K.one K.zero) K.one = K.one; lib_ring
    | succ j => rfl)

theorem derT_C (c : R) : derT K (Cp K c) = (polyR K).zero := by
  show derT K (emb K [c]) = (polyR K).zero
  rw [derT_emb]; rfl

theorem derT_one : derT K (polyR K).one = (polyR K).zero := derT_C K K.one

/-- **Chain rule.** -/
theorem derT_comp (q f : Pt K) : derT K (compT K q f) = (polyR K).mul (compT K q (derT K f)) (derT K q) := by
  show derT K (emb K (compP K q.1 f.1))
    = emb K (mulP K (emb K (compP K q.1 (emb K (der K f.1)).1)).1 (emb K (der K q.1)).1)
  rw [derT_emb]
  exact emb_ext K _ _ (fun j => by
    rw [compP_der K q.1 f.1 j]
    exact cf_mulP_congr K _ _ _ _
      (fun i => by rw [val_emb]; exact (compP_ceq K q.1 _ _ (cf_trim K _) i).symm)
      (fun i => (val_emb K _ i).symm) j)

end LibPtDer

#print axioms LibPtDer.der_ceq
#print axioms LibPtDer.derT_emb
#print axioms LibPtDer.derT_add
#print axioms LibPtDer.derT_neg
#print axioms LibPtDer.derT_zero
#print axioms LibPtDer.derT_mul
#print axioms LibPtDer.derT_X
#print axioms LibPtDer.derT_C
#print axioms LibPtDer.derT_one
#print axioms LibPtDer.derT_comp
