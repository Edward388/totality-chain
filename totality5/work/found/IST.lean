/-
  T165. found/IST — Nelson's internal set theory as a point: a new predicate
  `st` (standard) on the existing universe (here on ℕ, the core's NNO) with
  IST's principles as conditions on the parameter.
  * Idealization (instance for <): if every finite list of standard numbers
    has a common strict upper bound, then some y exceeds every standard x.
  * Consequence: there is a nonstandard natural number (st y fails).
  * Transfer/standardization are further conditions (cited); IST is a
    conservative extension of ZFC (line to T89, cited).

  Lean 4 core only, hand-written proofs, no axioms (conditions are hypotheses).
-/

namespace Found

namespace IST

def Ideal (st : Nat → Prop) : Prop :=
  (∀ S : List Nat, (∀ x, x ∈ S → st x) → ∃ y, ∀ x, x ∈ S → x < y) →
    ∃ y, ∀ x, st x → x < y

/-- every finite list has a strict upper bound (classical arithmetic fact, here constructive) -/
theorem bound : (S : List Nat) → ∃ y, ∀ x, x ∈ S → x < y
  | [] => ⟨0, fun _ h => nomatch h⟩
  | a :: S => match bound S with
    | ⟨y, hy⟩ => ⟨a + y + 1, fun x m => by
        cases m with
        | head => exact Nat.lt_succ_of_le (Nat.le_add_right a y)
        | tail _ m' => exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (hy x m')) (Nat.le_add_left y a))⟩

/-- idealization yields a nonstandard number -/
theorem nonstandard (st : Nat → Prop) (hI : Ideal st) : ∃ y, ¬ st y :=
  match hI (fun S _ => bound S) with
  | ⟨y, hy⟩ => ⟨y, fun s => Nat.lt_irrefl y (hy y s)⟩

end IST

end Found

#print axioms Found.IST.bound
#print axioms Found.IST.nonstandard
