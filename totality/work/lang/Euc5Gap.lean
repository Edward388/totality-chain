/-
  lang/Euc5Gap — T49 (general α at ℓ = 5, step 2): **five sorted points with consecutive gaps g_1..g_4 have
  Σ_{i<j} (u_j − u_i)² ≤ 6 (g_1 + g_2 + g_3 + g_4)²** (a pair crosses gap k in at most k(5 − k) ≤ 6 ways), as an exact
  identity with a nonnegative remainder.
    gap_ident, gap_bound
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi

namespace Euc5Gap

theorem gap_ident (g1 g2 g3 g4 : Nat) :
    (g1 * g1 + (g1 + g2) * (g1 + g2) + (g1 + g2 + g3) * (g1 + g2 + g3) + (g1 + g2 + g3 + g4) * (g1 + g2 + g3 + g4)
      + g2 * g2 + (g2 + g3) * (g2 + g3) + (g2 + g3 + g4) * (g2 + g3 + g4) + g3 * g3 + (g3 + g4) * (g3 + g4) + g4 * g4)
    + (2 * g1 * g1 + 2 * g4 * g4 + 6 * g1 * g2 + 8 * g1 * g3 + 10 * g1 * g4 + 4 * g2 * g3 + 8 * g2 * g4 + 6 * g3 * g4)
    = 6 * ((g1 + g2 + g3 + g4) * (g1 + g2 + g3 + g4)) := by
  lib_nat

theorem gap_bound (g1 g2 g3 g4 : Nat) :
    g1 * g1 + (g1 + g2) * (g1 + g2) + (g1 + g2 + g3) * (g1 + g2 + g3) + (g1 + g2 + g3 + g4) * (g1 + g2 + g3 + g4)
      + g2 * g2 + (g2 + g3) * (g2 + g3) + (g2 + g3 + g4) * (g2 + g3 + g4) + g3 * g3 + (g3 + g4) * (g3 + g4) + g4 * g4
    ≤ 6 * ((g1 + g2 + g3 + g4) * (g1 + g2 + g3 + g4)) := by
  rw [← gap_ident g1 g2 g3 g4]
  exact Nat.le_add_right _ _

end Euc5Gap

#print axioms Euc5Gap.gap_ident
#print axioms Euc5Gap.gap_bound
