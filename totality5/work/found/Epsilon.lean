/-
  T214. found/Epsilon — Hilbert's ε-calculus as a point of the chart: an
  ε-operator on a domain D (a value of the choice parameter, T89) with the
  critical axiom A(t) → A(εx.A(x)).
  * ∃ is definable: (∃ x, A x) ↔ A(εA);
  * ∀ is definable at the classical point: (∀ x, A x) ↔ A(ε¬A) (with
    excluded middle as a hypothesis variable);
  * ε gives the axiom of choice: ∀ a ∃ b R a b ⇒ a choice function a ↦ ε(R a);
  * extensional ε (coextensive predicates get the same witness) on Bool
    gives excluded middle (Diaconescu's argument, no propext): the line from
    the ε-point to the classical point (T66).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Epsilon

/-- an ε-operator with the critical axiom -/
structure Eps (D : Type) where
  eps : (D → Prop) → D
  crit : ∀ (A : D → Prop) (t : D), A t → A (eps A)

variable {D : Type} (E : Eps D)

/-- ∃ from ε -/
theorem ex_iff (A : D → Prop) : (∃ x, A x) ↔ A (E.eps A) :=
  ⟨fun ⟨t, h⟩ => E.crit A t h, fun h => ⟨_, h⟩⟩

/-- ∀ from ε, at the classical point -/
theorem all_iff (lem : ∀ p : Prop, p ∨ ¬ p) (A : D → Prop) : (∀ x, A x) ↔ A (E.eps (fun x => ¬ A x)) :=
  ⟨fun h => h _, fun h x => (lem (A x)).elim id
    (fun hn => absurd h (E.crit (fun x => ¬ A x) x hn))⟩

/-- ε gives choice functions -/
theorem choice (E : Eps D) {A : Type} (R : A → D → Prop) (h : ∀ a, ∃ b, R a b) : ∃ f : A → D, ∀ a, R a (f a) :=
  ⟨fun a => E.eps (R a), fun a => (h a).elim (fun b hb => E.crit (R a) b hb)⟩

/-- extensional ε -/
def Extensional : Prop := ∀ A B : D → Prop, (∀ x, A x ↔ B x) → E.eps A = E.eps B

/-- Diaconescu: an extensional ε on Bool decides every proposition -/
theorem diaconescu (E : Eps Bool) (hE : Extensional E) (p : Prop) : p ∨ ¬ p :=
  let U : Bool → Prop := fun b => b = true ∨ p
  let V : Bool → Prop := fun b => b = false ∨ p
  have hu : U (E.eps U) := E.crit U true (.inl rfl)
  have hv : V (E.eps V) := E.crit V false (.inl rfl)
  hu.elim
    (fun eu => hv.elim
      (fun ev => .inr (fun hp =>
        have e : E.eps U = E.eps V := hE U V (fun _ => ⟨fun _ => .inr hp, fun _ => .inr hp⟩)
        Bool.noConfusion (eu.symm.trans (e.trans ev))))
      (fun h => .inl h))
    (fun h => .inl h)

end Epsilon

end Found

#print axioms Found.Epsilon.ex_iff
#print axioms Found.Epsilon.all_iff
#print axioms Found.Epsilon.choice
#print axioms Found.Epsilon.diaconescu
