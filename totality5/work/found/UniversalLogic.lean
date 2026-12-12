/-
  T206. found/UniversalLogic — universal logic (Béziau) as a point: a logic
  is any set of formulas with a consequence relation; Tarskian logics satisfy
  reflexivity, monotonicity and cut (a free parameter with conditions).
  * Intuitionistic natural deduction (T65) is Tarskian.
  * Every semantic consequence (truth-preservation in a class of
    valuations: LP, K3, Heyting) is Tarskian.
  * Preferential consequence (T173) is not monotone: it sits outside the
    Tarskian class — the coordinate "monotonicity" separates them.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Minimal
import found.NonMono

namespace Found

namespace UL2

universe u v

structure Logic where
  F : Type u
  cons : (F → Prop) → F → Prop

def Reflexive (L : Logic.{u}) : Prop := ∀ Γ φ, Γ φ → L.cons Γ φ
def Monotone (L : Logic.{u}) : Prop := ∀ Γ Δ φ, (∀ x, Γ x → Δ x) → L.cons Γ φ → L.cons Δ φ
def Cut (L : Logic.{u}) : Prop := ∀ Γ Δ φ, (∀ x, Δ x → L.cons Γ x) → L.cons Δ φ → L.cons Γ φ

structure Tarskian (L : Logic.{u}) : Prop where
  refl : Reflexive L
  mono : Monotone L
  cut : Cut L

/-- intuitionistic natural deduction is Tarskian -/
def nd : Logic.{0} := ⟨Prp.Form, fun Γ φ => Prp.PD true Γ φ⟩

theorem nd_tarskian : Tarskian nd :=
  ⟨fun _ _ g => .hyp g, fun _ _ _ h d => Prp.mono d h, fun _ _ _ h d => Prp.cut d h⟩

/-- semantic consequence over any class of valuations is Tarskian -/
def sem (F : Type u) (Val : Type v) (holds : Val → F → Prop) : Logic.{u} :=
  ⟨F, fun Γ φ => ∀ v, (∀ x, Γ x → holds v x) → holds v φ⟩

theorem sem_tarskian (F : Type u) (Val : Type v) (holds : Val → F → Prop) : Tarskian (sem F Val holds) :=
  ⟨fun _ _ g _ h => h _ g,
   fun _ _ _ h c v hv => c v (fun x g => hv x (h x g)),
   fun _ _ _ h c v hv => c v (fun x g => h x g v hv)⟩

/-- preferential consequence (bird/penguin, T173) is not monotone -/
def prefLogic : Logic.{0} :=
  ⟨Bool → Prop, fun Γ φ => NonMono.nm NonMono.pref (fun w => ∀ ψ, Γ ψ → ψ w) φ⟩

theorem pref_not_monotone : ¬ Monotone prefLogic := fun h =>
  have k := h (fun ψ => ψ = (fun _ => True)) (fun ψ => ψ = (fun _ => True) ∨ ψ = (fun w => w = true))
    (fun w => w = false) (fun _ e => Or.inl e)
    (fun w m => match w, m with
      | false, _ => rfl
      | true, m => (m.2 false ⟨rfl, rfl⟩ (fun _ e => e ▸ trivial)).elim)
  Bool.noConfusion (k true ⟨fun _ e => e.elim (fun e1 => e1 ▸ trivial) (fun e2 => e2 ▸ rfl),
    fun _ hv hA => Bool.noConfusion (hv.1.symm.trans (hA (fun w => w = true) (Or.inr rfl)))⟩)

end UL2

end Found

#print axioms Found.UL2.nd_tarskian
#print axioms Found.UL2.sem_tarskian
#print axioms Found.UL2.pref_not_monotone
