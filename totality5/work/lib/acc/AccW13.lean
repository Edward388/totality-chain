/-
  lib/acc/AccW13.lean — T46 shared library, P vs NP cell 5' (wall W13 of work/PNP_MAG.md): a step that uses the
  assumption "the fixed language has ACC0 circuits of size n^k" multiplies a time exponent by k, while the step's gain
  divides it by at most a constant a. Then for k ≥ a the exponent never falls below its start, so no contradiction with
  a time hierarchy can come out, however many steps are taken.
    w13          k·e r ≤ a·e (r+1) for every step and a ≤ k  ⇒  e 0 ≤ e r for every r
    w13_no_hier  under the same hypotheses no step reaches an exponent below e 0 (the form a hierarchy contradiction needs)
    collapse_gain  (round 13a) removing an alternation by guessing a size-t^k circuit (cost c r ≥ k·e r) and gaining a
                 constant a from the extra alternation (a·e (r+1) ≥ c r)  ⇒  e 0 ≤ e r
    easy_wit_gain  (round 14a) witness formulas of size exponent w r ≥ k·e r obtained from the assumption, guessing them
                 gains at most a (a·e (r+1) ≥ w r)  ⇒  e 0 ≤ e r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSpeedLadder

namespace LibAccW13

/-- **W13: constant gain against a factor k.** -/
theorem w13 (a k : Nat) (ha : 0 < a) (hk : a ≤ k) (e : Nat → Nat) (he : ∀ r, k * e r ≤ a * e (r + 1)) :
    ∀ r, e 0 ≤ e r
  | 0 => Nat.le_refl _
  | r + 1 => by
    have ih := w13 a k ha hk e he r
    have h1 : a * e r ≤ a * e (r + 1) := Nat.le_trans (Nat.mul_le_mul_right _ hk) (he r)
    exact Nat.le_trans ih (Nat.le_of_mul_le_mul_left h1 ha)

/-- no step gets below the starting exponent. -/
theorem w13_no_hier (a k : Nat) (ha : 0 < a) (hk : a ≤ k) (e : Nat → Nat) (he : ∀ r, k * e r ≤ a * e (r + 1))
    (r : Nat) (hr : e r < e 0) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hr (w13 a k ha hk e he r))

/-- the exact ladder of AccSpeedLadder is an instance. -/
theorem ladder_inst (a k : Nat) (ha : 0 < a) (hk : a ≤ k) (e : Nat → Nat) (he : ∀ r, a * e (r + 1) = k * e r) :
    ∀ r, e 0 ≤ e r :=
  w13 a k ha hk e (fun r => Nat.le_of_eq (he r).symm)

/-- **Round 13a: collapsing the hierarchy does not help.** -/
theorem collapse_gain (a k : Nat) (ha : 0 < a) (hk : a ≤ k) (e c : Nat → Nat)
    (hguess : ∀ r, k * e r ≤ c r) (htrade : ∀ r, c r ≤ a * e (r + 1)) : ∀ r, e 0 ≤ e r :=
  w13 a k ha hk e (fun r => Nat.le_trans (hguess r) (htrade r))

/-- **Round 14a: easy witnesses from the assumption do not help.** -/
theorem easy_wit_gain (a k : Nat) (ha : 0 < a) (hk : a ≤ k) (e w : Nat → Nat)
    (hwit : ∀ r, k * e r ≤ w r) (hguess : ∀ r, w r ≤ a * e (r + 1)) : ∀ r, e 0 ≤ e r :=
  w13 a k ha hk e (fun r => Nat.le_trans (hwit r) (hguess r))

end LibAccW13

#print axioms LibAccW13.w13
#print axioms LibAccW13.w13_no_hier
#print axioms LibAccW13.ladder_inst
#print axioms LibAccW13.collapse_gain
#print axioms LibAccW13.easy_wit_gain
