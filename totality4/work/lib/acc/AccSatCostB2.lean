/-
  lib/acc/AccSatCostB2.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  second piece of the counted build (AccSatCostB): the seed tuples tupL of AccFqRounds (all t-tuples from a list) in
  the counted model of AccTableCost (one count per written cell, mapL and the copy in bindL).
    tupC, tup_val     tupL with its count: value = tupL L t
    tup_cnt           count (t + 1) = count t + 2·|L|·|L|^t
    tup_le            1 ≤ |L| ⇒ count t ≤ 2·(t + 1)·|L|^t (linear in the output size)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB1

namespace LibAccSatCostB2
open LibAccSmallBias LibAccFqRounds LibAccProdBad

/-- tupL with its count of written cells. -/
def tupC {A : Type} (L : List A) : Nat → List (List A) × Nat
  | 0 => ([[]], 1)
  | t + 1 => (bindL (fun a => mapL (fun τ => a :: τ) (tupC L t).1) L, (tupC L t).2 + 2 * (cntL L * cntL L ^ t))

theorem tup_val {A : Type} (L : List A) : ∀ t, (tupC L t).1 = tupL L t
  | 0 => rfl
  | t + 1 => by
    show bindL (fun a => mapL (fun τ => a :: τ) (tupC L t).1) L = bindL (fun a => mapL (fun τ => a :: τ) (tupL L t)) L
    rw [tup_val L t]

theorem tup_cnt {A : Type} (L : List A) (t : Nat) : (tupC L (t + 1)).2 = (tupC L t).2 + 2 * (cntL L * cntL L ^ t) := rfl

/-- **Counted tuples**: linear in the output size. -/
theorem tup_le {A : Type} (L : List A) (hL : 1 ≤ cntL L) : ∀ t, (tupC L t).2 ≤ 2 * (t + 1) * cntL L ^ t
  | 0 => Nat.le_succ 1
  | t + 1 => by
    have h := LibAccSatCostB1.ar_step _ _ _ _ hL (tup_le L hL t)
    have e : cntL L * cntL L ^ t = cntL L ^ (t + 1) := by
      show cntL L * cntL L ^ t = cntL L ^ t * cntL L
      exact Nat.mul_comm _ _
    exact Nat.le_trans h (Nat.le_of_eq (congrArg (fun z => 2 * (t + 1 + 1) * z) e))

end LibAccSatCostB2

#print axioms LibAccSatCostB2.tup_val
#print axioms LibAccSatCostB2.tup_cnt
#print axioms LibAccSatCostB2.tup_le
