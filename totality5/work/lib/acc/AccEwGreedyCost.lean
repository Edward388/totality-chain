/-
  lib/acc/AccEwGreedyCost.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A4c: the evaluation count of the
  greedy hitting set (AccEwGreedy.greedyH). A step on a family Cs evaluates every C at every ell-bit word (|Cs|·2^ell
  evaluations for the scores hitW) and once more to filter (|Cs|).
    gcost ell t Cs          the count, following greedyH
    filt_le                 |filtF w Cs| ≤ |Cs|
    gcost_le                gcost ell t Cs ≤ t·|Cs|·(2^ell + 1)
  The block for HitTarget at size 2^(εℓ) is then the factor |Cs| (all circuits of that size): the construction is
  fast exactly when the family is small, which is what attack A4d (small-bias families) aims at.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwGreedy

namespace LibAccEwGreedyCost
open LibAccEwSplit LibAccEwHit LibAccEwAvg LibAccEwGreedy

/-- evaluations of the greedy construction. -/
def gcost (ell : Nat) : Nat → List (List Bool → Bool) → Nat
  | 0, _ => 0
  | t + 1, Cs => Cs.length * 2 ^ ell + Cs.length + gcost ell t (filtF (best ell Cs) Cs)

theorem filt_le (w : List Bool) (Cs : List (List Bool → Bool)) : (filtF w Cs).length ≤ Cs.length :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (filt_hit w Cs))

/-- **The count is at most t·|Cs|·(2^ell + 1).** -/
theorem gcost_le (ell : Nat) : ∀ t Cs, gcost ell t Cs ≤ t * Cs.length * (2 ^ ell + 1)
  | 0, Cs => by show 0 ≤ 0 * Cs.length * (2 ^ ell + 1); rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | t + 1, Cs => by
    show Cs.length * 2 ^ ell + Cs.length + gcost ell t (filtF (best ell Cs) Cs) ≤ (t + 1) * Cs.length * (2 ^ ell + 1)
    have ih := gcost_le ell t (filtF (best ell Cs) Cs)
    have h2 : t * (filtF (best ell Cs) Cs).length * (2 ^ ell + 1) ≤ t * Cs.length * (2 ^ ell + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t (filt_le _ Cs))
    refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans ih h2) _) (Nat.le_of_eq ?_)
    generalize Cs.length = c
    generalize 2 ^ ell = P
    lib_nat

end LibAccEwGreedyCost

#print axioms LibAccEwGreedyCost.filt_le
#print axioms LibAccEwGreedyCost.gcost_le
