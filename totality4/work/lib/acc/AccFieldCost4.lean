/-
  lib/acc/AccFieldCost4.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F4: the
  counted tower degD of AccFieldTowerD. Model convention as in AccFieldCost3 (field operation, comparison and written
  cell cost 1).
    stepCost F r1      the cost of stepD F r1: 2 comparisons plus the Artin–Schreier step (allTP + asC search) or the
                       Kummer step (allTP + kumC search) or nothing
    stepCost_le        stepCost F r1 ≤ stepB F r1 := 2 + r1·L^(r1+1) + |els|·(e·(r1 + 2) + 2) + |els|·(m + 3)
                       (L = number of field elements, m = usz F / (r1 + 1))
    degCost F0 B n     the cost of degD F0 B n: the sum of the step costs along the least-prime-factor recursion
    degCost_succ       its unfolding equation
    degCost_le         if every step along the recursion costs ≤ X, then degCost F0 B n ≤ B·(X + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost3

namespace LibAccFieldCost4
open DetChain LibRing LibTPoly LibKumTower LibKumTowerList LibAccFieldStepD LibAccFactorD LibMod LibKumUnits
open LibAccFieldTowerD LibAccSatCostB22 LibAccFieldCost3

section Step
variable {R : Type}

/-- the counted step. -/
def stepCost (F : FFData R) (r1 : Nat) : Nat :=
  match Nat.decEq r1 F.p1 with
  | isTrue _ => 2 + ((allTPC F.els F.p1).2 + (asCC F).2)
  | isFalse _ => match Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue _ => 2 + ((allTPC F.els r1).2 + (kumCC F (dv (r1 + 1) (usz F))).2)
    | isFalse _ => 2

/-- the step bound. -/
def stepB (F : FFData R) (r1 : Nat) : Nat :=
  2 + (r1 * LibKumUnits.len F.els ^ (r1 + 1) + F.els.length * (F.e * (1 + (r1 + 1)) + 1 + 1) +
    F.els.length * (dv (r1 + 1) (usz F) + 2 + 1))

/-- **One counted step.** -/
theorem stepCost_le (F : FFData R) (r1 : Nat) (hL : 1 ≤ LibKumUnits.len F.els) : stepCost F r1 ≤ stepB F r1 := by
  unfold stepCost stepB
  cases Nat.decEq r1 F.p1 with
  | isTrue h =>
    refine Nat.add_le_add_left ?_ 2
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    rw [h]; exact stepAsC_le F hL
  | isFalse _ =>
    cases Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue _ =>
      refine Nat.add_le_add_left ?_ 2
      exact Nat.le_trans (stepKumC_le F r1 _ hL)
        (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    | isFalse _ => exact Nat.le_add_right 2 _

end Step

/-- the counted tower. -/
def degCost {R : Type} (F0 : FFData R) : Nat → Nat → Nat
  | 0, _ => 0
  | B + 1, n => match Nat.decLe 2 n with
    | isFalse _ => 1
    | isTrue _ => 1 + (degCost F0 B (dv (lpk n + 2) n * (lpk n + 1)) +
        stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1))

theorem degCost_succ {R : Type} (F0 : FFData R) (B n : Nat) (h2 : 2 ≤ n) :
    degCost F0 (B + 1) n = 1 + (degCost F0 B (dv (lpk n + 2) n * (lpk n + 1)) +
        stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1)) := by
  show (match Nat.decLe 2 n with
    | isFalse _ => 1
    | isTrue _ => 1 + (degCost F0 B (dv (lpk n + 2) n * (lpk n + 1)) +
        stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1))) = _
  cases Nat.decLe 2 n with
  | isFalse h => exact absurd h2 h
  | isTrue _ => rfl

/-- **The tower cost under a uniform step bound.** -/
theorem degCost_le {R : Type} (F0 : FFData R) (X : Nat)
    (hX : ∀ B m n, stepCost (degD F0 B m).2 (lpk n + 1) ≤ X) : ∀ B n, degCost F0 B n ≤ B * (X + 1)
  | 0, _ => Nat.zero_le _
  | B + 1, n => by
    unfold degCost
    cases Nat.decLe 2 n with
    | isFalse _ =>
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le X)) (Nat.le_add_left _ _)
    | isTrue _ =>
      have ih := degCost_le F0 X hX B (dv (lpk n + 2) n * (lpk n + 1))
      have hs := hX B (dv (lpk n + 2) n * (lpk n + 1)) n
      generalize degCost F0 B (dv (lpk n + 2) n * (lpk n + 1)) = a at ih
      generalize stepCost (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) = s at hs
      have e : 1 + (a + s) = a + (s + 1) := (Nat.add_comm 1 (a + s)).trans (Nat.add_assoc a s 1)
      rw [e, Nat.succ_mul]
      exact Nat.add_le_add ih (Nat.succ_le_succ hs)

end LibAccFieldCost4

#print axioms LibAccFieldCost4.stepCost_le
#print axioms LibAccFieldCost4.degCost_succ
#print axioms LibAccFieldCost4.degCost_le
