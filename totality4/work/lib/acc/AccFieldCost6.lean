/-
  lib/acc/AccFieldCost6.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F6: the
  tower count along its own recursion path. degCost_le (AccFieldCost4) asks for one step bound X over all towers
  degD F0 B m and all step primes, which no finite X meets (field sizes are unbounded in m); the explicit P of
  sat_save needs the bound only at the steps the recursion actually takes.
    stepsOK F0 X B n     every step taken by degD F0 B n costs at most X (defined along the recursion)
    stepsOK_of           a uniform bound gives stepsOK (so degCost_le is the special case)
    degCost_path         stepsOK F0 X B n → degCost F0 B n ≤ B·(X + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost5

namespace LibAccFieldCost6
open LibKumTower LibAccFieldTowerD LibAccFactorD LibMod LibAccFieldCost4

/-- every step along the recursion of degD F0 B n costs at most X. -/
def stepsOK {R : Type} (F0 : FFData R) (X : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | B + 1, n => 2 ≤ n → stepsOK F0 X B (dv (lpk n + 2) n * (lpk n + 1)) ∧
      stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) ≤ X

theorem stepsOK_of {R : Type} (F0 : FFData R) (X : Nat)
    (hX : ∀ B m n, stepCost (degD F0 B m).2 (lpk n + 1) ≤ X) : ∀ B n, stepsOK F0 X B n
  | 0, _ => trivial
  | B + 1, n => fun _ => ⟨stepsOK_of F0 X hX B _, hX B _ n⟩

/-- **The tower cost along its own path.** -/
theorem degCost_path {R : Type} (F0 : FFData R) (X : Nat) : ∀ B n, stepsOK F0 X B n → degCost F0 B n ≤ B * (X + 1)
  | 0, _, _ => Nat.zero_le _
  | B + 1, n, hp => by
    unfold degCost
    cases h2 : Nat.decLe 2 n with
    | isFalse _ =>
      show 1 ≤ (B + 1) * (X + 1)
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le X)) (Nat.le_add_left _ _)
    | isTrue h =>
      have hq := hp h
      have ih := degCost_path F0 X B _ hq.1
      have hs := hq.2
      show 1 + (degCost F0 B (dv (lpk n + 2) n * (lpk n + 1)) +
        stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1)) ≤ (B + 1) * (X + 1)
      generalize degCost F0 B (dv (lpk n + 2) n * (lpk n + 1)) = a at ih
      generalize stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) = s at hs
      have e : 1 + (a + s) = a + (s + 1) := (Nat.add_comm 1 (a + s)).trans (Nat.add_assoc a s 1)
      rw [e, Nat.succ_mul]
      exact Nat.add_le_add ih (Nat.succ_le_succ hs)

end LibAccFieldCost6

#print axioms LibAccFieldCost6.stepsOK_of
#print axioms LibAccFieldCost6.degCost_path
