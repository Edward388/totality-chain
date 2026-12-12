/-
  T142. found/SecondOrder2 — second-order logic as a point: the second-order
  quantifier ranges over a parameter D₂ ⊆ (A → Prop) (power operation of
  the core, or a sub-family of it).
  * Standard semantics: D₂ = all predicates; Henkin semantics: any D₂.
  * Henkin-valid ⇒ standard-valid (the standard model is one Henkin model).
  * Comprehension holds in the standard semantics and can fail in a Henkin
    model (D₂ = {∅}) — the line second-order (standard) ↔ many-sorted
    first-order (Henkin), cited for completeness.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: the ∀ P : A → Prop of standard semantics (impredicative Prop).
-/

namespace Found

namespace SO

universe u

inductive Fm where
  | app : Nat → Nat → Fm        -- P_i(x_j)
  | eq : Nat → Nat → Fm
  | neg : Fm → Fm
  | and : Fm → Fm → Fm
  | all1 : Fm → Fm              -- ∀x (de Bruijn on individual variables)
  | all2 : Fm → Fm              -- ∀P (de Bruijn on predicate variables)

variable {A : Type u}

def cons {α : Sort _} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => ρ n

def sat (D2 : (A → Prop) → Prop) : (Nat → A) → (Nat → A → Prop) → Fm → Prop
  | ρ, σ, .app i j => σ i (ρ j)
  | ρ, _, .eq i j => ρ i = ρ j
  | ρ, σ, .neg φ => ¬ sat D2 ρ σ φ
  | ρ, σ, .and φ ψ => sat D2 ρ σ φ ∧ sat D2 ρ σ ψ
  | ρ, σ, .all1 φ => ∀ x, sat D2 (cons x ρ) σ φ
  | ρ, σ, .all2 φ => ∀ P, D2 P → sat D2 ρ (cons P σ) φ

def full : (A → Prop) → Prop := fun _ => True

/-- Henkin-valid ⇒ standard-valid -/
theorem henkin_to_standard (φ : Fm) (h : ∀ D2 : (A → Prop) → Prop, ∀ ρ σ, sat D2 ρ σ φ) (ρ : Nat → A)
    (σ : Nat → A → Prop) : sat full ρ σ φ := h full ρ σ

/-- comprehension instance ∃P ∀x (P x ↔ x = x), written ¬∀P ¬∀x (P x ↔ x = x) with ↔ as two ∧'d ¬(·∧¬·) -/
def compr : Fm :=
  .neg (.all2 (.neg (.all1 (.and (.neg (.and (.app 0 0) (.neg (.eq 0 0))))
                                 (.neg (.and (.eq 0 0) (.neg (.app 0 0))))))))

theorem compr_standard (ρ : Nat → A) (σ : Nat → A → Prop) : sat full ρ σ compr :=
  fun h => h (fun _ => True) trivial (fun _ => ⟨fun k => k.2 rfl, fun k => k.2 trivial⟩)

/-- in the Henkin model D₂ = {∅} on an inhabited domain, comprehension fails -/
theorem compr_henkin_fails (a : A) (ρ : Nat → A) (σ : Nat → A → Prop) :
    ¬ sat (fun P => ∀ x, ¬ P x) ρ σ compr :=
  fun h => h (fun _ hP hall => (hall a).2 ⟨rfl, fun p => hP a p⟩)

end SO

end Found

#print axioms Found.SO.henkin_to_standard
#print axioms Found.SO.compr_standard
#print axioms Found.SO.compr_henkin_fails
