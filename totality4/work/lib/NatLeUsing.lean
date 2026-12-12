/-
  lib/NatLeUsing.lean — T46 shared library, cycle 155: natural-number inequality tactic using hypotheses `lib_nat_le_using [h₁, …]` (instead of omega).

  For each hypothesis hᵢ : xᵢ ≤ yᵢ, extract yᵢ = xᵢ + dᵢ (LibNatSub.le_ex), substitute for yᵢ in the goal, then close with lib_nat_le.
  (Core omega pulls in propext. yᵢ must appear verbatim in the goal; hypotheses are processed outermost first.)
  Tests: x ≤ y, y ≤ z ⇒ x ≤ z;  a ≤ b ⇒ 2a + 1 ≤ 2b + 1;  a ≤ b, c ≤ d ⇒ a c ≤ b d.
  Lean 4 core only, no axioms.
-/
import lib.NatLe
import lib.NatSub

namespace LibNatLeUsing
open Lean Meta Elab Tactic

elab "lib_nat_le_using" " [" hs:term,* "]" : tactic => withMainContext do
  for h in hs.getElems do
    evalTactic (← `(tactic| (obtain ⟨_, e⟩ := LibNatSub.le_ex $h; rw [e])))
  evalTactic (← `(tactic| lib_nat_le))

example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by lib_nat_le_using [h2, h1]
example (a b : Nat) (h : a ≤ b) : 2 * a + 1 ≤ 2 * b + 1 := by lib_nat_le_using [h]
example (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by lib_nat_le_using [h1, h2]

theorem t1 (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by lib_nat_le_using [h2, h1]
theorem t3 (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by lib_nat_le_using [h1, h2]

end LibNatLeUsing

#print axioms LibNatLeUsing.t1
#print axioms LibNatLeUsing.t3
