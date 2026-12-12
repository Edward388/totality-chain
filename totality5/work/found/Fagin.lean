/-
  T185. found/Fagin — descriptive complexity as a point (Fagin: NP =
  existential second-order logic on finite structures), certificate side:
  * An ESO property: "there is a colouring c with no monochromatic edge"
    (2-colourability) — the second-order ∃ guesses c, the first-order part
    is a check over the finite edge list.
  * The check is a Boolean function and is correct: check c E = true ⟺ c
    is proper on E — the polynomial-time verifier of the NP side.
  The converse (every NP property is ESO) is cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Fagin

def neq : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

theorem neq_true : (a b : Bool) → (neq a b = true ↔ a ≠ b)
  | true, true => ⟨fun h => Bool.noConfusion h, fun h => (h rfl).elim⟩
  | true, false => ⟨fun _ e => Bool.noConfusion e, fun _ => rfl⟩
  | false, true => ⟨fun _ e => Bool.noConfusion e, fun _ => rfl⟩
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => (h rfl).elim⟩

def check (c : Nat → Bool) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: E => neq (c u) (c v) && check c E

def Proper (c : Nat → Bool) (E : List (Nat × Nat)) : Prop := ∀ e, e ∈ E → c e.1 ≠ c e.2

theorem check_correct (c : Nat → Bool) : (E : List (Nat × Nat)) → (check c E = true ↔ Proper c E)
  | [] => ⟨(fun _ _ m => nomatch m), (fun _ => rfl)⟩
  | (u, v) :: E => by
    show (neq (c u) (c v) && check c E) = true ↔ _
    cases h1 : neq (c u) (c v) with
    | false =>
      exact ⟨fun h => Bool.noConfusion h, fun hp => by
        have := (neq_true _ _).mpr (hp (u, v) (.head _))
        rw [h1] at this
        exact Bool.noConfusion this⟩
    | true =>
      cases h2 : check c E with
      | false =>
        exact ⟨fun h => Bool.noConfusion h, fun hp => by
          have := (check_correct c E).mpr (fun e m => hp e (.tail _ m))
          rw [h2] at this
          exact Bool.noConfusion this⟩
      | true =>
        refine ⟨fun _ e m => ?_, fun _ => rfl⟩
        cases m with
        | head => exact (neq_true _ _).mp h1
        | tail _ m' => exact (check_correct c E).mp h2 e m'

/-- the ESO property: some colouring is proper -/
def TwoColourable (E : List (Nat × Nat)) : Prop := ∃ c : Nat → Bool, check c E = true

theorem eso_iff (E : List (Nat × Nat)) : TwoColourable E ↔ ∃ c, Proper c E :=
  ⟨fun ⟨c, h⟩ => ⟨c, (check_correct c E).mp h⟩, fun ⟨c, h⟩ => ⟨c, (check_correct c E).mpr h⟩⟩

end Fagin

end Found

#print axioms Found.Fagin.neq_true
#print axioms Found.Fagin.check_correct
#print axioms Found.Fagin.eso_iff
