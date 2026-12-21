/-
  lib/acc/AccMagNechCeil.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, CountCand; work/PNP_MAG.md 2026-12-20 15:10):
  the exponent comparison behind the Nechiporuk ceiling for gap-MCSP. The local oracle formula of AccMcspGapLocal has
  N + 1 oracle gates each reading k = N^{1/c+o(1)} truth-table bits; a Nechiporuk-type subfunction count on any block
  partition is then at most (total wires)·k ≈ N·k² = N^{1+2/c} (each oracle gate on a path adds at most k bits of outside
  constants). Magnification (AccMagGapWindow) needs threshold exponent ε with b(2+2k') ≤ a·c (ε = a/b, Σ3SAT ACC0 exponent
  k'). nech_below: for k' ≥ 1 and b ≥ 1 this forces 2b < a·c, i.e. 2/c < ε — the ceiling N^{1+2/c} lies strictly below
  the magnification threshold N^{1+ε}, with margin 2k'/c (nech_margin).
    nech_margin, nech_below
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagGapWindow

namespace LibAccMagNechCeil

/-- **Margin**: b(2+2k') = 2b + 2bk'. -/
theorem nech_margin (b k : Nat) : b * (2 + 2 * k) = 2 * b + 2 * b * k := by lib_nat

/-- **Ceiling exponent below the threshold**: b ≥ 1, k' ≥ 1, b(2+2k') ≤ a·c ⇒ 2b < a·c. -/
theorem nech_below (a b c k : Nat) (hb : 1 ≤ b) (hk : 1 ≤ k) (hw : b * (2 + 2 * k) ≤ a * c) : 2 * b < a * c := by
  rw [nech_margin] at hw
  have h2 : 1 ≤ 2 * b * k := Nat.le_trans hb (Nat.le_trans (Nat.le_of_eq (Nat.mul_one b).symm)
    (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm) (Nat.mul_le_mul_right b (by decide : 1 ≤ 2))) hk))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left h2 _)) hw

end LibAccMagNechCeil

#print axioms LibAccMagNechCeil.nech_margin
#print axioms LibAccMagNechCeil.nech_below
