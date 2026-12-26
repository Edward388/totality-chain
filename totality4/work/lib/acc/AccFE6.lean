/-
  lib/acc/AccFE6.lean — T46 shared library, P vs NP cell 5' (round 883, ladder FE). **Linear number of MOD_6 gates
  for the second count bit, any weights.** If the second count bit of n inputs is any function of r weighted sums mod 6
  (weights arbitrary, top function arbitrary), then n < 28 r + 28 (gates_lin). From AccFE5.fe_main
  (16^n <= 2 6^r 15^n) and the numeric fact 2 6^r 15^n < 16^n for n >= 28 r + 28 (big_lt), which rests on
  2 15^28 < 16^28 and 6 15^28 < 16^28 checked by evaluation. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFE5
namespace LibAccFE6
set_option autoImplicit false
open LibAccFE4 (thS cnt zr)
open LibAccFE5 (fe_main)
open LibAccSubXorTop (b2f)

theorem pw_add (a m : Nat) : ∀ k, a ^ (m + k) = a ^ m * a ^ k
  | 0 => by show a ^ m = a ^ m * 1; rw [Nat.mul_one]
  | k + 1 => by
    show a ^ (m + k) * a = a ^ m * (a ^ k * a)
    rw [pw_add a m k]; generalize a ^ m = x; generalize a ^ k = y; lib_nat

theorem mul_lt2 {x y u v : Nat} (h1 : x + 1 ≤ y) (h2 : u + 1 ≤ v) : x * u + 1 ≤ y * v := by
  have h := Nat.mul_le_mul h1 h2
  have e : x * u + 1 ≤ (x + 1) * (u + 1) := by
    have q : (x + 1) * (u + 1) = x * u + 1 + (x + u) := by lib_nat
    rw [q]; exact Nat.le_add_right _ _
  exact Nat.le_trans e h

section
variable (b c : Nat) (h2 : 2 * b ^ 28 + 1 ≤ c ^ 28) (h6 : 6 * b ^ 28 + 1 ≤ c ^ 28) (hbc : b + 1 ≤ c)

include h2 h6 in
theorem big_r : ∀ r : Nat, 2 * 6 ^ r * b ^ (28 * r + 28) + 1 ≤ c ^ (28 * r + 28)
  | 0 => h2
  | r + 1 => by
    have e0 : 28 * (r + 1) + 28 = (28 * r + 28) + 28 := by lib_nat
    have e1 : 2 * 6 ^ (r + 1) * b ^ (28 * (r + 1) + 28) = (2 * 6 ^ r * b ^ (28 * r + 28)) * (6 * b ^ 28) := by
      rw [e0, pw_add b (28 * r + 28) 28, Nat.pow_succ]
      generalize 6 ^ r = x; generalize b ^ (28 * r + 28) = y; generalize b ^ 28 = z; lib_nat
    have e2 : c ^ (28 * (r + 1) + 28) = c ^ (28 * r + 28) * c ^ 28 := by
      rw [e0, pw_add c (28 * r + 28) 28]
    rw [e1, e2]
    exact mul_lt2 (big_r r) h6

include h2 h6 hbc in
theorem big_lt (r : Nat) : ∀ m, 2 * 6 ^ r * b ^ (28 * r + 28 + m) + 1 ≤ c ^ (28 * r + 28 + m)
  | 0 => big_r b c h2 h6 r
  | m + 1 => by
    show 2 * 6 ^ r * (b ^ (28 * r + 28 + m) * b) + 1 ≤ c ^ (28 * r + 28 + m) * c
    have h := mul_lt2 (big_lt r m) hbc
    have e : 2 * 6 ^ r * (b ^ (28 * r + 28 + m) * b) = 2 * 6 ^ r * b ^ (28 * r + 28 + m) * b := by
      generalize 6 ^ r = x; generalize b ^ (28 * r + 28 + m) = y; lib_nat
    rw [e]; exact h
end

theorem base2 : 2 * 15 ^ 28 + 1 ≤ 16 ^ 28 := Nat.le_of_ble_eq_true rfl
theorem base6 : 6 * 15 ^ 28 + 1 ≤ 16 ^ 28 := Nat.le_of_ble_eq_true rfl

theorem le_of_nn (a b : Nat) (h : Int.NonNeg ((a : Int) - (b : Int))) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨d, hd⟩ := Nat.le.dest hab
    have e : (a : Int) - (b : Int) = Int.negSucc d := by
      rw [← hd]
      show (a : Int) - ((a : Int) + 1 + (d : Int)) = -((d : Int) + 1)
      lib_int
    rw [e] at h
    nomatch h
  | inr h' => exact h'

/-- **Linear gate lower bound: n < 28 r + 28.** -/
theorem gates_lin (W : Nat → List Nat) (r n : Nat) (top : List Nat → Bool)
    (hC : ∀ x : Nat → Bool, b2f (cnt n x) = top (thS W n x (zr r))) : n < 28 * r + 28 := by
  cases Nat.lt_or_ge n (28 * r + 28) with
  | inl h => exact h
  | inr h =>
    obtain ⟨m, hm⟩ := Nat.le.dest h
    have q := le_of_nn _ _ (fe_main W r n top hC)
    rw [← hm] at q
    exact absurd (Nat.lt_of_lt_of_le (big_lt 15 16 base2 base6 (Nat.le_refl 16) r m) q) (Nat.lt_irrefl _)

end LibAccFE6

#print axioms LibAccFE6.pw_add
#print axioms LibAccFE6.base2
#print axioms LibAccFE6.base6
#print axioms LibAccFE6.mul_lt2
#print axioms LibAccFE6.big_r
#print axioms LibAccFE6.big_lt
#print axioms LibAccFE6.le_of_nn
#print axioms LibAccFE6.gates_lin
