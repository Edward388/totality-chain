/-
  lib/acc/AccEwFpWall.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5h: the Razborov–Smolensky wall over
  F_p (p = q + 1). Over F_p one round errs with probability ≤ 1/p and costs degree q per layer, so t rounds give
  error p^(−t) at degree D = (q·t)^d. On Boolean inputs a degree-D function is still hit by the low-weight words
  lw ell D, of which there are at least 2^D (AccEwProb.lw_big), and
    two_pow_ge     2^q ≥ q + 1
    fp_wall        1 ≤ q, 1 ≤ t, 1 ≤ d, 1 ≤ gc, (q t)^d ≤ ell ⇒ (q + 1)^t < 2 · (|lw ell ((q t)^d)| · gc)
  so the hitting requirement 2 · |lw| · gc ≤ p^t fails for every prime as for p = 2 (AccEwRSWall.rs_wall).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwLitPrune

namespace LibAccEwFpWall
open LibAccEwLowWt LibAccEwProb LibAccEwParam LibAccEwRSWall

theorem two_pow_ge : ∀ q : Nat, q + 1 ≤ 2 ^ q
  | 0 => Nat.le_refl 1
  | q + 1 => by
    show q + 2 ≤ 2 ^ q * 2
    have h := two_pow_ge q
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right (q + 2) q) (Nat.le_of_eq (by lib_nat : q + 2 + q = (q + 1) * 2))) (Nat.mul_le_mul_right 2 h)

/-- **The F_p wall.** -/
theorem fp_wall (ell q t d gc : Nat) (hq : 1 ≤ q) (ht : 1 ≤ t) (hd : 1 ≤ d) (hg : 1 ≤ gc) (hD : (q * t) ^ d ≤ ell) :
    (q + 1) ^ t < 2 * ((lw ell ((q * t) ^ d)).length * gc) := by
  have hqt : 1 ≤ q * t := Nat.le_trans (Nat.le_of_eq rfl) (Nat.mul_le_mul hq ht)
  have h1 : (q + 1) ^ t ≤ 2 ^ (q * t) := by
    rw [← pow_mul']; exact pow_le_base (two_pow_ge q) t
  have h2 : 2 ^ (q * t) ≤ (lw ell ((q * t) ^ d)).length :=
    Nat.le_trans (two_pow_mono (pow_ge_base (q * t) d hqt hd)) (lw_big ell _ hD)
  have h3 : (lw ell ((q * t) ^ d)).length ≤ (lw ell ((q * t) ^ d)).length * gc :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hg)
  have h0 : 0 < (q + 1) ^ t := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pow _ (Nat.le_add_left 1 q) t)
  generalize (lw ell ((q * t) ^ d)).length * gc = M at h3
  have h4 : (q + 1) ^ t ≤ M := Nat.le_trans h1 (Nat.le_trans h2 h3)
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h0) (Nat.le_trans (Nat.add_le_add_left h4 _)
    (Nat.le_trans (Nat.add_le_add_right h4 _) (Nat.le_of_eq (Nat.two_mul M).symm)))

end LibAccEwFpWall

#print axioms LibAccEwFpWall.two_pow_ge
#print axioms LibAccEwFpWall.fp_wall
