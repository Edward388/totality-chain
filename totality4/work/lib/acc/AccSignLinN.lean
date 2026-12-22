import lib.acc.AccSignLin
/-
  lib/acc/AccSignLinN.lean — T46 shared library, P vs NP cell 5' (round 356, wall W58: explicit linear bound).
  Explicit form of AccSignLin.lin_mod5: with L = 12 (s + 1) the hypothesis 6^L · 6^s < 7^L holds, since
  6^L · 6^s ≤ 6^(13 (s+1)) = (6^13)^(s+1) < (7^12)^(s+1) = 7^L (7^12 = 13841287201 > 13060694016 = 6^13).
  Hence every general depth-2 MOD_6 formula (any bottom gates of the form w · f(Σ a_j x_j mod 6), any top function)
  computing MOD_5 on n bits has n < 48 (s + 1) bottom gates' worth: s ≥ n/48 − 1 (lin_mod5_n).
    pw_add, pw_mul, pw_le_exp, pw_lt_base, key12, lin_mod5_n
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignLinN
open LibAccTopGen (ComputesGT)
open LibAccSignMod5 (BG)
open LibAccSignLin (lin_mod5 pow6_pos)

theorem pw_add (b a : Nat) : ∀ c, b ^ (a + c) = b ^ a * b ^ c
  | 0 => (Nat.mul_one _).symm
  | c + 1 => by
    show b ^ (a + c) * b = b ^ a * (b ^ c * b)
    rw [pw_add b a c]
    generalize b ^ a = P; generalize b ^ c = Q; lib_nat

theorem pw_mul (b a : Nat) : ∀ k, b ^ (a * k) = (b ^ a) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [show a * (k + 1) = a * k + a by lib_nat, pw_add, pw_mul b a k]
    rfl

theorem pw_le_exp (a : Nat) : ∀ c, 6 ^ a ≤ 6 ^ (a + c)
  | 0 => Nat.le_refl _
  | c + 1 => by
    show 6 ^ a ≤ 6 ^ (a + c) * 6
    exact Nat.le_trans (pw_le_exp a c) (Nat.le_mul_of_pos_right _ (by decide))

theorem pw_lt_base (x y : Nat) (h : x < y) : ∀ k, x ^ (k + 1) < y ^ (k + 1)
  | 0 => by show 1 * x < 1 * y; rw [Nat.one_mul, Nat.one_mul]; exact h
  | k + 1 => by
    show x ^ (k + 1) * x < y ^ (k + 1) * y
    have ih := pw_lt_base x y h k
    have yp : 0 < y ^ (k + 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) ih
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt ih)) (Nat.mul_lt_mul_of_pos_left h yp)

/-- **6^(12 (s+1)) · 6^s < 7^(12 (s+1)).** -/
theorem key12 (s : Nat) : 6 ^ (12 * (s + 1)) * 6 ^ s < 7 ^ (12 * (s + 1)) := by
  have a : 6 ^ (12 * (s + 1)) * 6 ^ s ≤ 6 ^ (13 * (s + 1)) := by
    rw [← pw_add, show 13 * (s + 1) = (12 * (s + 1) + s) + 1 by lib_nat]
    exact pw_le_exp _ 1
  have b : 6 ^ (13 * (s + 1)) < 7 ^ (12 * (s + 1)) := by
    rw [pw_mul, pw_mul]
    exact pw_lt_base (6 ^ 13) (7 ^ 12) (by decide) s
  exact Nat.lt_of_le_of_lt a b

/-- **A general depth-2 MOD_6 formula with s bottom gates computing MOD_5 on n bits has n < 48 (s + 1).** -/
theorem lin_mod5_n (Gs : List BG) (n : Nat) (F : Nat → Bool) (w0 : Nat) (hc : ComputesGT n F w0 Gs) :
    n < 48 * (Gs.length + 1) := by
  match Nat.lt_or_ge n (48 * (Gs.length + 1)) with
  | .inl h => exact h
  | .inr h =>
    exact absurd (lin_mod5 Gs (12 * (Gs.length + 1)) n (key12 Gs.length)
      (by rw [show 12 * (Gs.length + 1) * 4 = 48 * (Gs.length + 1) by lib_nat]; exact h) F w0 hc) (fun f => f)

end LibAccSignLinN

#print axioms LibAccSignLinN.pw_add
#print axioms LibAccSignLinN.pw_mul
#print axioms LibAccSignLinN.pw_le_exp
#print axioms LibAccSignLinN.pw_lt_base
#print axioms LibAccSignLinN.key12
#print axioms LibAccSignLinN.lin_mod5_n
