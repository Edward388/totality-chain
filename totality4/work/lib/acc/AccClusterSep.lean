/-
  lib/acc/AccClusterSep.lean — T46 shared library, P vs NP cell 5' (round 753). **Partner groups of different large
  gates are separate.** If a set G of at most m inputs shares at least m - 3 inputs with S0 and at least m - 3 with
  S1, then S0 and S1 share at least m - 6 inputs (shared_partner); so the top-degree partners (AccTopPartners) of two
  maximal gates whose sets meet in fewer than m - 6 inputs are different gates. Proved by the pointwise inequality
  [G and S0] + [G and S1] <= [G] + [S0 and S1] summed over the inputs (incl_excl).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWires32Sq
namespace LibAccClusterSep
set_option autoImplicit false
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz)

/-- **Inclusion-exclusion inequality.** -/
theorem incl_excl (G S0 S1 : Nat → Bool) : ∀ n,
    cntS G S0 n + cntS G S1 n ≤ sz G n + cntS S0 S1 n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cntS G S0 n + cond (G n && S0 n) 1 0 + (cntS G S1 n + cond (G n && S1 n) 1 0)
      ≤ sz G n + cond (G n && true) 1 0 + (cntS S0 S1 n + cond (S0 n && S1 n) 1 0)
    have ih := incl_excl G S0 S1 n
    have pt : cond (G n && S0 n) 1 0 + cond (G n && S1 n) 1 0 ≤ cond (G n && true) 1 0 + cond (S0 n && S1 n) 1 0 := by
      cases G n <;> cases S0 n <;> cases S1 n <;> decide
    have e1 : cntS G S0 n + cond (G n && S0 n) 1 0 + (cntS G S1 n + cond (G n && S1 n) 1 0)
        = (cntS G S0 n + cntS G S1 n) + (cond (G n && S0 n) 1 0 + cond (G n && S1 n) 1 0) := by
      generalize cntS G S0 n = a; generalize cntS G S1 n = b
      generalize cond (G n && S0 n) 1 0 = c; generalize cond (G n && S1 n) 1 0 = d; lib_nat
    have e2 : sz G n + cond (G n && true) 1 0 + (cntS S0 S1 n + cond (S0 n && S1 n) 1 0)
        = (sz G n + cntS S0 S1 n) + (cond (G n && true) 1 0 + cond (S0 n && S1 n) 1 0) := by
      generalize sz G n = a; generalize cntS S0 S1 n = b
      generalize cond (G n && true) 1 0 = c; generalize cond (S0 n && S1 n) 1 0 = d; lib_nat
    rw [e1, e2]
    exact Nat.add_le_add ih pt

/-- **A shared partner forces a large overlap.** -/
theorem shared_partner (G S0 S1 : Nat → Bool) (n m : Nat) (hG : sz G n ≤ m)
    (h0 : m ≤ cntS G S0 n + 3) (h1 : m ≤ cntS G S1 n + 3) : m + m ≤ m + cntS S0 S1 n + 6 := by
  have ie := incl_excl G S0 S1 n
  have a : m + m ≤ cntS G S0 n + cntS G S1 n + 6 := by
    have e : cntS G S0 n + cntS G S1 n + 6 = (cntS G S0 n + 3) + (cntS G S1 n + 3) := by
      generalize cntS G S0 n = a; generalize cntS G S1 n = b; lib_nat
    rw [e]; exact Nat.add_le_add h0 h1
  exact Nat.le_trans a (Nat.add_le_add_right (Nat.le_trans ie (Nat.add_le_add_right hG _)) 6)

end LibAccClusterSep

#print axioms LibAccClusterSep.incl_excl
#print axioms LibAccClusterSep.shared_partner
