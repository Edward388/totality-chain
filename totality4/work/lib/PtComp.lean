/-
  lib/PtComp.lean — T46 shared library: composition with a fixed polynomial q is a ring endomorphism of
  the polynomial ring Pt K of lib/PolyCRing, and composition is associative on Pt K:
    compT q f            f ∘ q, in normal form
    compT_emb            compT q (emb f) = emb (compP q f)
    compT_add, compT_mul, compT_neg, compT_zero, compT_one     ring map
    compT_X, compT_C     x ∘ q = q,  c ∘ q = c
    compT_assoc          (f ∘ r) ∘ q = f ∘ (r ∘ q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyEv
import lib.CompBridge
import lib.ChebComp

namespace LibPtComp
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyComp LibCompLaws
  LibCompBridge LibPolyEv

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Composition f ∘ q in normal form. -/
def compT (q f : Pt K) : Pt K := emb K (compP K q.1 f.1)

theorem compT_emb (q : Pt K) (f : List R) : compT K q (emb K f) = emb K (compP K q.1 f) :=
  emb_ext K _ _ (compP_ceq K q.1 _ _ (cf_trim K f))

theorem compT_add (q f g : Pt K) :
    compT K q ((polyR K).add f g) = (polyR K).add (compT K q f) (compT K q g) := by
  show compT K q (emb K (addP K f.1 g.1)) = (polyR K).add (emb K (compP K q.1 f.1)) (emb K (compP K q.1 g.1))
  rw [compT_emb, ← emb_add]
  exact emb_ext K _ _ (compP_add K q.1 f.1 g.1)

theorem compT_mul (q f g : Pt K) :
    compT K q ((polyR K).mul f g) = (polyR K).mul (compT K q f) (compT K q g) := by
  show compT K q (emb K (mulP K f.1 g.1)) = (polyR K).mul (emb K (compP K q.1 f.1)) (emb K (compP K q.1 g.1))
  rw [compT_emb, ← emb_mul]
  exact emb_ext K _ _ (compP_mul K q.1 g.1 f.1)

theorem compT_neg (q f : Pt K) : compT K q ((polyR K).neg f) = (polyR K).neg (compT K q f) := by
  show compT K q (emb K (mulC K (K.neg K.one) f.1)) = (polyR K).neg (emb K (compP K q.1 f.1))
  rw [compT_emb, ← emb_neg]
  exact emb_ext K _ _ (compP_mulC K q.1 _ f.1)

theorem compT_zero (q : Pt K) : compT K q (polyR K).zero = (polyR K).zero := rfl

theorem compT_one (q : Pt K) : compT K q (polyR K).one = (polyR K).one := by
  show compT K q (emb K [K.one]) = emb K [K.one]
  rw [compT_emb]
  exact emb_ext K _ _ (LibChebComp.comp_T0 K q.1)

theorem compT_X (q : Pt K) : compT K q (Xp K) = q := by
  show compT K q (emb K [K.zero, K.one]) = q
  rw [compT_emb]
  exact (emb_ext K _ _ (LibChebComp.comp_T1 K q.1)).trans (Subtype.ext q.2)

theorem compT_C (q : Pt K) (c : R) : compT K q (Cp K c) = Cp K c := by
  show compT K q (emb K [c]) = emb K [c]
  rw [compT_emb]
  exact emb_ext K _ _ (fun j => by
    rw [cf_compP_cons, cf_mulP_zero_r K q.1 (compP K q.1 []) (fun _ => rfl)]; lib_ring)

/-- **Associativity of composition.** -/
theorem compT_assoc (q r f : Pt K) : compT K q (compT K r f) = compT K (compT K q r) f := by
  show compT K q (emb K (compP K r.1 f.1)) = emb K (compP K (emb K (compP K q.1 r.1)).1 f.1)
  rw [compT_emb]
  exact emb_ext K _ _ (fun j => (compP_assoc K q.1 r.1 f.1 j).trans
    (compP_inner K _ _ (fun i => (cf_trim K _ i).symm) f.1 j))

end LibPtComp

#print axioms LibPtComp.compT_emb
#print axioms LibPtComp.compT_add
#print axioms LibPtComp.compT_mul
#print axioms LibPtComp.compT_neg
#print axioms LibPtComp.compT_zero
#print axioms LibPtComp.compT_one
#print axioms LibPtComp.compT_X
#print axioms LibPtComp.compT_C
#print axioms LibPtComp.compT_assoc
