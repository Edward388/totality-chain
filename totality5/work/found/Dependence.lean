/-
  T175. found/Dependence — dependence (and IF) logic as a point: team
  semantics, truth of a formula on a set of assignments (a team).
  * Dependence atom =(x, y): on the team, the value of x determines y.
  * Downward closure for the atom, conjunction and the split disjunction.
  * Not flat: =(x, y) holds on every singleton team but not on their union
    (countermodel) — the line to first-order logic is "flat formulas".

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Team

universe u

variable {D : Type u}

def Team (D : Type u) : Type u := (Nat → D) → Prop

def dep (x y : Nat) (T : Team D) : Prop := ∀ s s', T s → T s' → s x = s' x → s y = s' y

def sub (T T' : Team D) : Prop := ∀ s, T s → T' s

theorem dep_down {x y : Nat} {T T' : Team D} (h : sub T T') (d : dep x y T') : dep x y T :=
  fun s s' hs hs' => d s s' (h s hs) (h s' hs')

/-- split (tensor) disjunction -/
def tensor (P Q : Team D → Prop) (T : Team D) : Prop :=
  ∃ T₁ T₂ : Team D, (∀ s, T s → T₁ s ∨ T₂ s) ∧ P T₁ ∧ Q T₂

def Down (P : Team D → Prop) : Prop := ∀ T T', sub T T' → P T' → P T

theorem tensor_down (P Q : Team D → Prop) (hP : Down P) (hQ : Down Q) : Down (tensor P Q) :=
  fun T _ h ⟨T₁, T₂, cov, p, q⟩ =>
    ⟨fun s => T s ∧ T₁ s, fun s => T s ∧ T₂ s,
     fun s hs => (cov s (h s hs)).elim (fun a => Or.inl ⟨hs, a⟩) (fun b => Or.inr ⟨hs, b⟩),
     hP _ _ (fun _ a => a.2) p, hQ _ _ (fun _ a => a.2) q⟩

def single (s0 : Nat → Bool) : Team Bool := fun s => ∀ n, s n = s0 n

theorem dep_single (s0 : Nat → Bool) (x y : Nat) : dep x y (single s0) :=
  fun _ _ hs hs' _ => (hs y).trans (hs' y).symm

/-- not flat: two singletons satisfy =(0,1), their union does not -/
theorem not_flat :
    ¬ dep 0 1 (fun s => single (fun _ => false) s ∨ single (fun n => match n with | 1 => true | _ => false) s) :=
  fun h => Bool.noConfusion (h (fun _ => false) (fun n => match n with | 1 => true | _ => false)
    (Or.inl (fun _ => rfl)) (Or.inr (fun _ => rfl)) rfl)

end Team

end Found

#print axioms Found.Team.dep_down
#print axioms Found.Team.tensor_down
#print axioms Found.Team.dep_single
#print axioms Found.Team.not_flat
