/-
  T192. found/Truth — theories of truth as a point, via Lawvere's
  fixed-point theorem on the function-space operation (T59, op 2).

  * Lawvere: if e : A → (A → B) is point-surjective (every g : A → B is
    e a up to pointwise ≈), then every f : B → B has a fixed point up to ≈.
  * Corollaries: Cantor (no point-surjection A → (A → Prop) up to ↔),
    and Tarski-style undefinability: no "truth predicate" T on codes with
    T(code φ) ↔ φ for all predicates φ obtained by diagonalisation; liar.
  * Kripke's partial truth (fixed points of the Kleene jump, T140) is the
    line to three-valued logic (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Truth

universe u v

/-- Lawvere's fixed-point theorem, with an arbitrary equivalence on B -/
theorem lawvere {A : Type u} {B : Type v} (R : B → B → Prop)
    (e : A → A → B) (surj : ∀ g : A → B, ∃ a, ∀ x, R (e a x) (g x)) (f : B → B) :
    ∃ b, R b (f b) :=
  match surj (fun x => f (e x x)) with
  | ⟨a, h⟩ => ⟨e a a, h a⟩

/-- Cantor: no point-surjection A → (A → Prop) up to ↔ -/
theorem cantor {A : Type u} (e : A → A → Prop) : ¬ ∀ g : A → Prop, ∃ a, ∀ x, (e a x ↔ g x) :=
  fun surj => match lawvere (fun p q : Prop => p ↔ q) e surj Not with
  | ⟨b, h⟩ => have n : ¬ b := fun hb => h.mp hb hb
              n (h.mpr n)

/-- Tarski-style undefinability: a "truth predicate" T on codes A with a
  diagonal substitution sub (sub a x codes "e a applied to x") cannot satisfy
  T (sub a x) ↔ e a x for every a, x, when every predicate on A is some e a -/
theorem undefinable {A : Type u} (e : A → A → Prop) (T : A → Prop) (sub : A → A → A)
    (hT : ∀ a x, T (sub a x) ↔ e a x)
    (hrep : ∀ g : A → Prop, ∃ a, ∀ x, (e a x ↔ g x)) : False :=
  match hrep (fun x => ¬ T (sub x x)) with
  | ⟨a, h⟩ =>
    have k : T (sub a a) ↔ ¬ T (sub a a) := (hT a a).trans (h a)
    have n : ¬ T (sub a a) := fun t => k.mp t t
    n (k.mpr n)

end Truth

end Found

#print axioms Found.Truth.lawvere
#print axioms Found.Truth.cantor
#print axioms Found.Truth.undefinable
