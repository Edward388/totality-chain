/-
  lib/acc/AccW5ModR.lean — T46 shared library, P vs NP cell 5' (round 1670, route (m1)): W5 circuits compute MOD_r for
  every r ≤ 5. The counter automaton cf r (state a goes to (a + 1) mod r on input 1) has at most 5 states, so
  AccW5Dfa.dfa_comp turns any CompG (AccG M) circuit for W5-STCONN on m + 2 layers into a circuit of the same depth,
  at most as many wires and the same gate type that outputs [b = (number of ones among x 0, ..., x (m+1)) mod r]
  for every b < 5 (w5_modr). For M divisible by 2 the parity target of AccW5ParQ is computed by one MOD_M gate,
  so the composite-modulus cell needs a target MOD_r with r not dividing M (r = 5 for M = 6); this is its circuit.
    cntN, cf, cf_lt, md_zero, run_cf, w5_modr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Dfa
namespace LibAccW5ModR
set_option autoImplicit false
open LibMod (md)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG gok AccG CompG)
open LibAccW5Lit (dr)
open LibAccW5Dfa (run dfa_comp)

/-- the number of ones among x 0, ..., x (n - 1). -/
def cntN (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntN x n + bI (x n)

/-- the counter automaton modulo r. -/
def cf (r : Nat) (_ : Nat) (u : Bool) (a : Nat) : Nat := cond u (md r (a + 1)) a

theorem cf_lt (r : Nat) (hr0 : 0 < r) (hr : r ≤ 5) (l : Nat) (u : Bool) (a : Nat) (ha : a < 5) : cf r l u a < 5 := by
  cases u
  · exact ha
  · exact Nat.lt_of_lt_of_le (LibMod.md_lt hr0 (a + 1)) hr

theorem md_zero (r : Nat) (hr0 : 0 < r) : md r 0 = 0 := LibMod.md_of_lt hr0 hr0

theorem run_cf (r : Nat) (hr0 : 0 < r) (x : Nat → Bool) : ∀ n, run (cf r) x 0 n = md r (cntN x n)
  | 0 => (md_zero r hr0).symm
  | n + 1 => by
    show cf r n (x n) (run (cf r) x 0 n) = md r (cntN x n + bI (x n))
    rw [run_cf r hr0 x n]
    cases x n
    · show md r (cntN x n) = md r (cntN x n + 0)
      rfl
    · show md r (md r (cntN x n) + 1) = md r (cntN x n + 1)
      exact LibMod.md_add_l hr0 (cntN x n) 1

/-- **W5 circuits give MOD_r circuits of the same depth, wires and gate type (r ≤ 5).** -/
theorem w5_modr (M : Nat) (hM : 0 < M) (r : Nat) (hr0 : 0 < r) (hr : r ≤ 5) (m D W : Nat)
    (hC : CompG (AccG M) (m + 2) D W) :
    ∃ C : List (Lay × Nat), okC (2 * (m + 2)) C ∧ lastK (2 * (m + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ (x : Nat → Bool) (b : Nat), b < 5 →
        upG (strip C) (fun j => bI (dr x j)) (5 * 0 + b) = bI (Nat.beq b (md r (cntN x (m + 2)))) :=
  match dfa_comp M hM m D W hC (cf r) (cf_lt r hr0 hr) 0 (by decide) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x b hb => by rw [h6 x b hb, run_cf r hr0 x]⟩

end LibAccW5ModR

#print axioms LibAccW5ModR.cf_lt
#print axioms LibAccW5ModR.md_zero
#print axioms LibAccW5ModR.run_cf
#print axioms LibAccW5ModR.w5_modr
