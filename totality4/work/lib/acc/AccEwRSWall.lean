/-
  lib/acc/AccEwRSWall.lean — T46 shared library, P vs NP cell 4 (A3-EW): the exact wall between the F_2
  Razborov–Smolensky approximation (AccEwAF5.rs_f2: degree D = t^d, at each input at most gc · (2^K)^t / 2^t bad
  mask lists, AccEwAF3.bad_cnt) and the probabilistic low-weight hitting theorem (AccEwProb2.prob_hit2, which needs
  2 · |lw ell D| · E1 ≤ |Ps|). With E1 / |Ps| = gc / 2^t the requirement is 2 · |lw ell D| · gc ≤ 2^t, and
    rs_wall     1 ≤ d, 1 ≤ t, 1 ≤ gc, t^d ≤ ell ⇒ 2^t < 2 · (|lw ell (t^d)| · gc)
  so the requirement never holds: the degree grows at least as fast as the error exponent.
    pow_ge_base   1 ≤ d, 1 ≤ t ⇒ t ≤ t^d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAF5

namespace LibAccEwRSWall
open LibAccEwLowWt LibAccEwProb LibAccEwParam

theorem pow_ge_base (t d : Nat) (ht : 1 ≤ t) (hd : 1 ≤ d) : t ≤ t ^ d :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul t).symm) (pow_le_exp ht hd)

theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := pow_le_exp (Nat.le_succ 1) h

/-- **The wall.** -/
theorem rs_wall (ell t d gc : Nat) (ht : 1 ≤ t) (hd : 1 ≤ d) (hg : 1 ≤ gc) (hD : t ^ d ≤ ell) :
    2 ^ t < 2 * ((lw ell (t ^ d)).length * gc) := by
  have h1 : 2 ^ t ≤ (lw ell (t ^ d)).length :=
    Nat.le_trans (two_pow_mono (pow_ge_base t d ht hd)) (lw_big ell (t ^ d) hD)
  have h2 : (lw ell (t ^ d)).length ≤ (lw ell (t ^ d)).length * gc :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hg)
  have h3 : 0 < 2 ^ t := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pow 2 (Nat.le_succ 1) t)
  generalize (lw ell (t ^ d)).length * gc = M at h2
  have h4 : 2 ^ t ≤ M := Nat.le_trans h1 h2
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h3) (Nat.le_trans (Nat.add_le_add_left h4 _)
    (Nat.le_trans (Nat.add_le_add_right h4 _) (Nat.le_of_eq (Nat.two_mul M).symm)))

end LibAccEwRSWall

#print axioms LibAccEwRSWall.pow_ge_base
#print axioms LibAccEwRSWall.two_pow_mono
#print axioms LibAccEwRSWall.rs_wall
