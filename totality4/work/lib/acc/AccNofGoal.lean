/-
  lib/acc/AccNofGoal.lean — T46 shared library, P vs NP cell 5' (round 33 of work/PNP_MAG.md): the number-on-forehead
  route to ACC0 lower bounds packaged so that exactly two inputs remain, both as explicit hypotheses:
    Conv K S   (the Beigel–Tarui / Yao conversion, not yet in the chain): every ACC0 formula of size ≤ s for F becomes
               an h ∘ (count of AND terms) circuit with terms of at most K s variables and at most S s terms
    NofGoal    (wall W6, exact form): for the partition part, F has no protocol SumProt part (K s) (S s)
  nof_to_acc: Conv + NofGoal ⇒ F has no ACC0 formula of size ≤ s. The circuit model is a parameter (any type C with
  an evaluation and a size), so the statement is independent of which ACC0 encoding the chain uses.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofCoEd
import lib.acc.AccNofFanin

namespace LibAccNofGoal
open LibAccMagNof LibAccNofFanin

/-- the conversion hypothesis for one function F and size bound s. -/
def Conv (C : Type) (ev : C → (Nat → Bool) → Bool) (size : C → Nat) (F : (Nat → Bool) → Bool) (K S : Nat → Nat)
    (s : Nat) : Prop :=
  ∀ c : C, size c ≤ s → (∀ x, ev c x = F x) →
    ∃ (h : Nat → Bool) (Ts : List (List Nat)), AllLen (K s) Ts ∧ Ts.length ≤ S s ∧ ∀ x, F x = h (cntT x Ts)

/-- W6 in its exact form, at size s. -/
def NofGoal (part : Nat → Nat) (F : (Nat → Bool) → Bool) (K S : Nat → Nat) (s : Nat) : Prop :=
  ¬ SumProt part (K s) (S s) F

/-- **NOF route, packaged.** -/
theorem nof_to_acc (C : Type) (ev : C → (Nat → Bool) → Bool) (size : C → Nat) (F : (Nat → Bool) → Bool)
    (K S : Nat → Nat) (s : Nat) (part : Nat → Nat) (hc : Conv C ev size F K S s) (hg : NofGoal part F K S s) :
    ∀ c : C, size c ≤ s → ¬ ∀ x, ev c x = F x :=
  fun c hs he => match hc c hs he with
    | ⟨h, Ts, hk, hl, hF⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (nof_fanin_lb part (K s) (S s) F hg h Ts hk hF) hl)

/-- NofGoal is monotone in the term bound (a goal at a larger S gives the goal at every smaller S). By AccNofCoEd.nof_coed,
    NofGoal can never hold for co-ED with at least three players, so it must be aimed at other functions. -/
theorem goal_mono (part : Nat → Nat) (F : (Nat → Bool) → Bool) (K S S' : Nat → Nat) (s : Nat) (hS : S s ≤ S' s)
    (hg : NofGoal part F K S' s) : NofGoal part F K S s :=
  fun h => hg (sum_mono part (K s) (S s) (S' s) hS F h)

end LibAccNofGoal

#print axioms LibAccNofGoal.nof_to_acc
#print axioms LibAccNofGoal.goal_mono
