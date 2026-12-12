/-
  T173. found/NonMono — nonmonotonic reasoning as a point: preferential
  models (KLM) on the relation coordinate (a preference relation on worlds);
  A |~ B :⟺ every preferred-minimal A-world is a B-world.
  * Reflexivity, right weakening, And hold; monotonicity fails (the
    bird/penguin countermodel) — the line to classical consequence is
    "empty preference" (all A-worlds minimal).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace NonMono

universe u

variable {W : Type u} (lt : W → W → Prop)

def Minimal (A : W → Prop) (w : W) : Prop := A w ∧ ∀ v, lt v w → ¬ A v

def nm (A B : W → Prop) : Prop := ∀ w, Minimal lt A w → B w

theorem refl (A : W → Prop) : nm lt A A := fun _ h => h.1

theorem right_weak (A B C : W → Prop) (h : nm lt A B) (hBC : ∀ w, B w → C w) : nm lt A C :=
  fun w m => hBC w (h w m)

theorem and_rule (A B C : W → Prop) (h1 : nm lt A B) (h2 : nm lt A C) : nm lt A (fun w => B w ∧ C w) :=
  fun w m => ⟨h1 w m, h2 w m⟩

/-- empty preference gives classical consequence -/
theorem classical_of_empty (A B : W → Prop) : nm (fun _ _ => False) A B ↔ ∀ w, A w → B w :=
  ⟨fun h w a => h w ⟨a, fun _ f => f.elim⟩, fun h w m => h w m.1⟩

/-- worlds: `true` = penguin, `false` = normal bird; normal is preferred -/
def pref (v w : Bool) : Prop := v = false ∧ w = true

theorem not_monotone :
    nm pref (fun _ => True) (fun w => w = false) ∧
    ¬ nm pref (fun w => True ∧ w = true) (fun w => w = false) := by
  constructor
  · intro w m
    cases w with
    | false => rfl
    | true => exact (m.2 false ⟨rfl, rfl⟩ trivial).elim
  · intro h
    exact Bool.noConfusion (h true ⟨⟨trivial, rfl⟩, fun v hv hA => Bool.noConfusion (hv.1.symm.trans hA.2)⟩)

end NonMono

end Found

#print axioms Found.NonMono.refl
#print axioms Found.NonMono.right_weak
#print axioms Found.NonMono.and_rule
#print axioms Found.NonMono.classical_of_empty
#print axioms Found.NonMono.not_monotone
