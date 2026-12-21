/-
  lib/PtDomain.lean — T46 shared library: if the coefficient ring has no zero divisors then neither has the
  polynomial ring Pt K of lib/PolyCRing:
    emb_self             emb a = a for a in normal form
    X_cancel             x h = 0  ⇒  h = 0
    evP0_cons            (c + x p)(0) = c
    dom_list             emb f · emb g = 0  ⇒  emb f = 0 ∨ emb g = 0
    pt_nozd              NoZD K  ⇒  NoZD (polyR K)
    pt_cancel            NoZD K, f ≠ 0, f g = f h  ⇒  g = h
  The proof reads the constant term of a product and cancels a factor x, by induction on the two lists.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFactor

namespace LibPtDomain
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPolyCRingDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem emb_self (a : Pt K) : emb K a.1 = a := Subtype.ext a.2

theorem X_cancel (h : Pt K) (e : (polyR K).mul (Xp K) h = (polyR K).zero) : h = (polyR K).zero := by
  have e1 : emb K (K.zero :: h.1) = emb K [] := by
    rw [emb_cons0, emb_self]; exact e
  have e2 := (emb_eq_iff K _ _).1 e1
  exact (emb_self K h).symm.trans (emb_ext K h.1 [] (fun j => e2 (j + 1)))

theorem evP0_cons (c : R) (p : List R) : evP K K.zero (emb K (c :: p)) = c := by
  rw [evP_emb]; show K.add c (K.mul K.zero (ev K p K.zero)) = c; lib_ring

theorem dom_cons (hK : NoZD K) (c : R) (f' : List R)
    (ih : ∀ g : List R, (polyR K).mul (emb K f') (emb K g) = (polyR K).zero →
      emb K f' = (polyR K).zero ∨ emb K g = (polyR K).zero) :
    ∀ g : List R, (polyR K).mul (emb K (c :: f')) (emb K g) = (polyR K).zero →
      emb K (c :: f') = (polyR K).zero ∨ emb K g = (polyR K).zero
  | [], _ => Or.inr rfl
  | d :: g', e => by
    have hcd : K.mul c d = K.zero := by
      have h0 := congrArg (evP K K.zero) e
      rw [evP_mul, evP0_cons, evP0_cons] at h0
      exact h0
    cases hK c d hcd with
    | inl hc =>
      have hf : emb K (c :: f') = (polyR K).mul (Xp K) (emb K f') := by rw [hc]; exact emb_cons0 K f'
      rw [hf] at e
      have e' : (polyR K).mul (emb K f') (emb K (d :: g')) = (polyR K).zero :=
        X_cancel K _ (by rw [← e]; lib_ring)
      cases ih _ e' with
      | inl h0 => exact Or.inl (by rw [hf, h0]; lib_ring)
      | inr h0 => exact Or.inr h0
    | inr hd =>
      have hg : emb K (d :: g') = (polyR K).mul (Xp K) (emb K g') := by rw [hd]; exact emb_cons0 K g'
      rw [hg] at e
      have e' : (polyR K).mul (emb K (c :: f')) (emb K g') = (polyR K).zero :=
        X_cancel K _ (by rw [← e]; lib_ring)
      cases dom_cons hK c f' ih g' e' with
      | inl h0 => exact Or.inl h0
      | inr h0 => exact Or.inr (by rw [hg, h0]; lib_ring)

theorem dom_list (hK : NoZD K) : ∀ f g : List R, (polyR K).mul (emb K f) (emb K g) = (polyR K).zero →
    emb K f = (polyR K).zero ∨ emb K g = (polyR K).zero
  | [], _, _ => Or.inl rfl
  | c :: f', g, e => dom_cons K hK c f' (dom_list hK f') g e

/-- **No zero divisors in R[x].** -/
theorem pt_nozd (hK : NoZD K) : NoZD (polyR K) := fun a b e => by
  have h := dom_list K hK a.1 b.1 (by rw [emb_self, emb_self]; exact e)
  cases h with
  | inl h0 => exact Or.inl ((emb_self K a).symm.trans h0)
  | inr h0 => exact Or.inr ((emb_self K b).symm.trans h0)

/-- Cancellation of a nonzero factor. -/
theorem pt_cancel (hK : NoZD K) (f g h : Pt K) (hf : f ≠ (polyR K).zero)
    (e : (polyR K).mul f g = (polyR K).mul f h) : g = h := by
  have e0 : (polyR K).mul f ((polyR K).add g ((polyR K).neg h)) = (polyR K).zero := by
    have : (polyR K).mul f ((polyR K).add g ((polyR K).neg h))
        = (polyR K).add ((polyR K).mul f g) ((polyR K).neg ((polyR K).mul f h)) := by lib_ring
    rw [this, e]; lib_ring
  cases pt_nozd K hK _ _ e0 with
  | inl h0 => exact absurd h0 hf
  | inr h0 =>
    have : g = (polyR K).add ((polyR K).add g ((polyR K).neg h)) h := by lib_ring
    rw [this, h0]; lib_ring

end LibPtDomain

#print axioms LibPtDomain.emb_self
#print axioms LibPtDomain.X_cancel
#print axioms LibPtDomain.evP0_cons
#print axioms LibPtDomain.dom_cons
#print axioms LibPtDomain.dom_list
#print axioms LibPtDomain.pt_nozd
#print axioms LibPtDomain.pt_cancel
