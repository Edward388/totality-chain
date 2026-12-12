/-
  T120. found/MLTTVariants — extensional versus intensional MLTT as two
  values of one condition (UIP) on the identity types of the CwF parameter.
  * Extensional: the family model (T152) — identity reflects, UIP holds.
  * Intensional: the groupoid (Hofmann–Streicher) reading of the universe —
    identities between types are equivalences (data), and UIP fails: Bool
    has two distinct self-identifications (identity and negation).
    Univalence makes these the paths of the universe (Agda: ua, T127).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.CwF

namespace Found

namespace MLTTV

universe u

structure Equiv (A B : Type u) where
  fwd : A → B
  bwd : B → A
  left : ∀ a, bwd (fwd a) = a
  right : ∀ b, fwd (bwd b) = b

def idE (A : Type u) : Equiv A A := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

def notE : Equiv Bool Bool :=
  ⟨fun b => !b, fun b => !b, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩

/-- UIP fails for identities-as-equivalences -/
theorem not_uip : (idE Bool).fwd true ≠ notE.fwd true := fun e => Bool.noConfusion e

/-- while in the extensional family model all identity proofs agree (T152) -/
theorem uip_extensional {Γ : Type} (A : Γ → Type) (a b : (γ : Γ) → A γ)
    (h k : (γ : Γ) → CwF.Id A a b γ) (γ : Γ) : h γ = k γ := CwF.id_uip A a b h k γ

end MLTTV

end Found

#print axioms Found.MLTTV.not_uip
#print axioms Found.MLTTV.uip_extensional
