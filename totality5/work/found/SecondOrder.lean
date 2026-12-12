/-
  T84. found/SecondOrder — second-order arithmetic and reverse mathematics
  as points: ω-models (ℕ, D) with D ⊆ P(ℕ) (the power operation of the core
  restricted by a parameter), comprehension for a class of predicates.
  * Classes: decidable (Δ⁰₀/recursive, RCA₀'s base), Σ⁰₁ (∃ over decidable,
    the ACA₀ direction), all predicates (Z₂).
  * Comprehension is monotone in the class: Z₂ ⇒ Σ⁰₁ ⇒ decidable — the
    inclusion chain RCA₀ ⊆ ACA₀ ⊆ … ⊆ Z₂ as conditions on D.
  * The full ω-model D = P(ℕ) satisfies all; the empty D fails even
    decidable comprehension. WKL₀, ATR₀, Π¹₁-CA₀ are further class values
    (cited).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: D ⊆ (ℕ → Prop) (Prop-valued predicates).
-/

namespace Found

namespace RM

def DecP (P : Nat → Prop) : Prop := ∀ n, P n ∨ ¬ P n

def Sigma1 (P : Nat → Prop) : Prop := ∃ Q : Nat → Nat → Prop, (∀ n m, Q n m ∨ ¬ Q n m) ∧ ∀ n, P n ↔ ∃ m, Q n m

def Comp (C : (Nat → Prop) → Prop) (D : (Nat → Prop) → Prop) : Prop :=
  ∀ P, C P → ∃ X, D X ∧ ∀ n, X n ↔ P n

theorem comp_mono {C C' : (Nat → Prop) → Prop} (h : ∀ P, C P → C' P) (D : (Nat → Prop) → Prop) :
    Comp C' D → Comp C D := fun k P hP => k P (h P hP)

theorem dec_sigma1 (P : Nat → Prop) (h : DecP P) : Sigma1 P :=
  ⟨fun n _ => P n, fun n _ => h n, fun _ => ⟨fun p => ⟨0, p⟩, fun ⟨_, p⟩ => p⟩⟩

/-- the chain: Z₂-comprehension ⇒ Σ⁰₁ ⇒ decidable -/
theorem chain (D : (Nat → Prop) → Prop) (h : Comp (fun _ => True) D) :
    Comp Sigma1 D ∧ Comp DecP D :=
  ⟨comp_mono (fun _ _ => trivial) D h, comp_mono (fun _ _ => trivial) D h⟩

theorem full_model : Comp (fun _ => True) (fun _ => True) := fun P _ => ⟨P, trivial, fun _ => Iff.rfl⟩

theorem empty_fails : ¬ Comp DecP (fun _ => False) :=
  fun h => match h (fun _ => True) (fun _ => Or.inl trivial) with
  | ⟨_, f, _⟩ => f

end RM

end Found

#print axioms Found.RM.comp_mono
#print axioms Found.RM.dec_sigma1
#print axioms Found.RM.chain
#print axioms Found.RM.full_model
#print axioms Found.RM.empty_fails
