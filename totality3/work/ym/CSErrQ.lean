/-
  ym/CSErrQ — T45C-g5 step 6d(i): the Cauchy–Schwarz inequality from a form that is nonnegative only up to an
  error (pure rational algebra).  If x² p + 2xy q + y² r ≥ −(|x| + |y|)² E for all rationals x, y with E > 0, then
      q² ≤ (p + 2E)(r + 2E),
  by the discriminant lemma of lib/OField applied to the form with p + 2E, r + 2E, which is nonnegative because
  2(x² + y²) = (|x| + |y|)² + (|x| − |y|)².  With |p|, |r| ≤ B this is q² ≤ p r + 2E(p + r) + 4E², the
  error form needed by CSErr.cs_iter_err.
    absQ          every rational is ±(a nonnegative rational)
    p_lower       p ≥ −E (the form at (1, 0))
    shifted_nn    t² (p + 2E) + 2 t q + (r + 2E) ≥ 0 for every rational t
    cs_err_form   q² ≤ (p + 2E)(r + 2E)
    formErr_mono  the hypothesis survives a larger E (so E = T_N + ε avoids the case T_N = 0)
    cs_err_bound  p, r ≤ B ⇒ q² ≤ p r + 4BE + 4E²
  Lean 4 core only, no axioms.
-/
import ym.ApproxCS
import lib.OField
import lib.RatField

namespace CSErrQ

open LibRat LibRing Open.YangMillsC.RatORing

/-- the hypothesis: the form is ≥ −(px + py)² E at x = ±px, y = ±py -/
def FormErr (p q r E : Q) : Prop :=
  ∀ x y px py : Q, ratPos.nn px → ratPos.nn py → (x = px ∨ x = ratR.neg px) → (y = py ∨ y = ratR.neg py) →
    ratO.le (ratR.neg (ratR.mul (ratR.mul (ratR.add px py) (ratR.add px py)) E)) (ApproxCS.qf x y p q r)

/-- every rational is ±(a nonnegative rational) -/
theorem absQ (t : Q) : ∃ pt, ratPos.nn pt ∧ (t = pt ∨ t = ratR.neg pt) := by
  cases LibOF.le_total ratR ratPos ratOF ratR.zero t with
  | inl h => exact ⟨t, nn_of_eq (by unfold sub; lib_ring) h, Or.inl rfl⟩
  | inr h => exact ⟨ratR.neg t, nn_of_eq (by unfold sub; lib_ring) h, Or.inr (by lib_ring)⟩

/-- the form at (1, 0): p ≥ −E -/
theorem p_lower (p q r E : Q) (h : FormErr p q r E) : ratPos.nn (ratR.add p E) := by
  have h1 := h ratR.one ratR.zero ratR.one ratR.zero (LibOF.nn_one ratR ratPos) (nn_of_eq (by first | (unfold sub; lib_ring) | lib_ring)
    (ratPos.nn_sq ratR.zero)) (Or.inl rfl) (Or.inl rfl)
  unfold ApproxCS.qf at h1
  exact nn_of_eq (by unfold sub; lib_ring) h1

/-- the shifted form is nonnegative: t² (p + 2E) + 2 t q + (r + 2E) ≥ 0 -/
theorem shifted_nn (p q r E : Q) (hE : ratPos.nn E) (h : FormErr p q r E) (t : Q) :
    ratPos.nn (ratR.add (ratR.add (ratR.mul (ratR.add p (ratR.add E E)) (ratR.mul t t))
      (ratR.mul (castZ ratR 2) (ratR.mul q t))) (ratR.add r (ratR.add E E))) := by
  obtain ⟨pt, hpt, et⟩ := absQ t
  have h1 := h t ratR.one pt ratR.one hpt (LibOF.nn_one ratR ratPos) et (Or.inl rfl)
  have hsq : ratR.mul t t = ratR.mul pt pt := by
    cases et with
    | inl e => rw [e]
    | inr e => rw [e]; lib_ring
  have d := ratPos.nn_mul _ _ hE (ratPos.nn_sq (ratR.add pt (ratR.neg ratR.one)))
  have s := ratPos.nn_add _ _ h1 d
  unfold ApproxCS.qf at s
  rw [hsq] at s
  rw [hsq]
  exact nn_of_eq (by unfold sub; lib_ring) s

/-- **Cauchy–Schwarz with an error**: q² ≤ (p + 2E)(r + 2E) -/
theorem cs_err_form (p q r E : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (h : FormErr p q r E) :
    ratO.le (ratR.mul q q) (ratR.mul (ratR.add p (ratR.add E E)) (ratR.add r (ratR.add E E))) := by
  have hp := p_lower p q r E h
  have ha : ratPos.nn (ratR.add p (ratR.add E E)) := nn_of_eq (by first | (unfold sub; lib_ring) | lib_ring) (ratPos.nn_add _ _ hp hE)
  have h0 : ratR.add p (ratR.add E E) ≠ ratR.zero := fun e0 => by
    have hn : ratPos.nn (ratR.neg E) := nn_of_eq (show ratR.add p E = ratR.neg E by
      rw [show ratR.add p E = ratR.add (ratR.add p (ratR.add E E)) (ratR.neg E) by lib_ring, e0]; lib_ring) hp
    exact hE0 (LibOF.OF.antisymm ratOF E hE hn)
  have hd := LibOF.discriminant ratR ratPos ratOF _ q _ ha h0 (shifted_nn p q r E hE h)
  exact nn_of_eq (by unfold sub; lib_ring) hd

/-- a larger error keeps the hypothesis: E ≤ E′ ⇒ FormErr E ⇒ FormErr E′ -/
theorem formErr_mono (p q r E E' : Q) (hEE : ratO.le E E') (h : FormErr p q r E) : FormErr p q r E' := by
  intro x y px py hpx hpy ex ey
  have h1 := h x y px py hpx hpy ex ey
  have d := ratPos.nn_mul _ _ (ratPos.nn_sq (ratR.add px py)) hEE
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ h1 d)

/-- **the bounded form**: with p, r ≤ B (and p + r ≥ −2E from the form): q² ≤ p r + (4 B E + 4 E²) -/
theorem cs_err_bound (p q r E B : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (h : FormErr p q r E)
    (hpB : ratO.le p B) (hrB : ratO.le r B) :
    ratO.le (ratR.mul q q) (ratR.add (ratR.mul p r)
      (ratR.add (ratR.mul (ratR.add (ratR.add B B) (ratR.add B B)) E) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E))) := by
  have c := cs_err_form p q r E hE hE0 h
  have d1 := ratPos.nn_mul _ _ (ratPos.nn_add _ _ hE hE) hpB
  have d2 := ratPos.nn_mul _ _ (ratPos.nn_add _ _ hE hE) hrB
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ c (ratPos.nn_add _ _ d1 d2))

end CSErrQ

#print axioms CSErrQ.absQ
#print axioms CSErrQ.p_lower
#print axioms CSErrQ.shifted_nn
#print axioms CSErrQ.cs_err_form
#print axioms CSErrQ.formErr_mono
#print axioms CSErrQ.cs_err_bound
