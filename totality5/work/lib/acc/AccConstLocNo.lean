/-
  lib/acc/AccConstLocNo.lean — T46 shared library, P vs NP cell 5' (round 21 of work/PNP_MAG.md): reductions whose output
  bits have constant size never fall in the window of AccNonlocWin.
  Exponents are scaled integers: the truth-table length is N = m^(A/D) with A, D natural numbers.
    loc_need   gap_red_no with constant c, d: N^(1 + 2/c') ≥ m^(2-o(1)), i.e. 2c'·D ≤ A·(c'+2)
    win_need   the window of the amplification bound: A·(c'+3+4k) < 2c'·D
    const_no   the two are incompatible: no constant-size-bit reduction is in the window
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNonlocWin

namespace LibAccConstLocNo

/-- Monotonicity of multiplication on the left, written out. -/
theorem mul_le_mul_l (a x y : Nat) (h : x ≤ y) : a * x ≤ a * y := Nat.mul_le_mul_left a h

/-- **Constant-size output bits are never in the window.** -/
theorem const_no (A D c' k : Nat) (hloc : 2 * c' * D ≤ A * (c' + 2)) (hwin : A * (c' + 3 + 4 * k) < 2 * c' * D) :
    False := by
  have h1 : c' + 2 ≤ c' + 3 + 4 * k := Nat.le_trans (Nat.le_succ (c' + 2)) (Nat.le_add_right (c' + 3) (4 * k))
  have h2 : A * (c' + 2) ≤ A * (c' + 3 + 4 * k) := mul_le_mul_l A _ _ h1
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hloc h2) hwin)

end LibAccConstLocNo

#print axioms LibAccConstLocNo.mul_le_mul_l
#print axioms LibAccConstLocNo.const_no
