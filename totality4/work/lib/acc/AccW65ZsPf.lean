/-
  lib/acc/AccW65ZsPf.lean — T46 shared library, P vs NP cell 5' (round 1390). **Proof of the round-871 statement W65zs**
  with C = 500: among n >= 500 (t + 1) inputs, any t weight rows over Z_6 admit a selection of inputs whose weighted
  counts are 0 mod 6 in every row and whose number is 2 or 3 mod 4 (w65zs_23), in particular not divisible by 4 (w65zs).
  From AccZs4Lin.zs4_lin; the arithmetic side 2 * 4^(20t+2) * 15^n < 16^n for n >= 500 (t+1) reduces to the single
  numeral fact 4^20 * 15^500 <= 16^500 (c500), checked by Nat.ble. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZs4Lin
import lib.acc.AccW65Zs
namespace LibAccW65ZsPf
set_option autoImplicit false
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccW65Zs (zsq W65zs)

set_option exponentiation.threshold 600 in
theorem c500 : 4 ^ 20 * 15 ^ 500 ≤ 16 ^ 500 := Nat.le_of_ble_eq_true rfl

theorem pw_add (a p : Nat) : ∀ q, a ^ (p + q) = a ^ p * a ^ q
  | 0 => by show a ^ p = a ^ p * 1; rw [Nat.mul_one]
  | q + 1 => by
    show a ^ (p + q) * a = a ^ p * (a ^ q * a)
    rw [pw_add a p q]; generalize a ^ p = x; generalize a ^ q = y; lib_nat

theorem pw_mul (a b : Nat) : ∀ m, (a * b) ^ m = a ^ m * b ^ m
  | 0 => rfl
  | m + 1 => by
    show (a * b) ^ m * (a * b) = a ^ m * a * (b ^ m * b)
    rw [pw_mul a b m]; generalize a ^ m = x; generalize b ^ m = y; lib_nat

theorem pw_pw (a p : Nat) : ∀ m, (a ^ p) ^ m = a ^ (p * m)
  | 0 => rfl
  | m + 1 => by
    show (a ^ p) ^ m * a ^ p = a ^ (p * (m + 1))
    rw [pw_pw a p m, show p * (m + 1) = p * m + p by lib_nat, pw_add]

theorem pw_le (a b : Nat) (h : a ≤ b) : ∀ m, a ^ m ≤ b ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.mul_le_mul (pw_le a b h m) h

theorem pw_pos (a : Nat) (h : 0 < a) : ∀ m, 0 < a ^ m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_le_mul (pw_pos a h m) h

theorem lt_mul_r {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c h
  have h2 : a * c < (a + 1) * c := by
    rw [show (a + 1) * c = a * c + c by lib_nat]
    exact Nat.lt_add_of_pos_right hc
  exact Nat.lt_of_lt_of_le h2 h1

/-- the arithmetic side of zs4_lin for n >= 500 (t+1). -/
theorem arith (t n : Nat) (hn : 500 * (t + 1) ≤ n) : 2 * 4 ^ (20 * t + 2) * 15 ^ n < 4 ^ n * 4 ^ n := by
  obtain ⟨e, he⟩ := Nat.le.dest hn
  -- 4^(20(t+1)) * 15^(500(t+1)) <= 16^(500(t+1))
  have h1 : 4 ^ (20 * (t + 1)) * 15 ^ (500 * (t + 1)) ≤ 16 ^ (500 * (t + 1)) := by
    rw [← pw_pw 4 20, ← pw_pw 15 500, ← pw_pw 16 500, ← pw_mul]
    exact pw_le _ _ c500 _
  have h2 : 4 ^ (20 * (t + 1)) * 15 ^ n ≤ 16 ^ n := by
    rw [← he, pw_add 15, pw_add 16]
    calc 4 ^ (20 * (t + 1)) * (15 ^ (500 * (t + 1)) * 15 ^ e)
        = (4 ^ (20 * (t + 1)) * 15 ^ (500 * (t + 1))) * 15 ^ e := by
          generalize 4 ^ (20 * (t + 1)) = x; generalize 15 ^ (500 * (t + 1)) = y; generalize 15 ^ e = z; lib_nat
      _ ≤ 16 ^ (500 * (t + 1)) * 16 ^ e := Nat.mul_le_mul h1 (pw_le 15 16 (by decide) e)
  have h3 : 2 * 4 ^ (20 * t + 2) < 4 ^ (20 * (t + 1)) := by
    rw [show 20 * (t + 1) = (20 * t + 2) + 18 by lib_nat, pw_add 4 (20 * t + 2) 18]
    have hp := pw_pos 4 (by decide) (20 * t + 2)
    have : 2 * 4 ^ (20 * t + 2) < 4 ^ 18 * 4 ^ (20 * t + 2) := lt_mul_r (by decide) hp
    rw [Nat.mul_comm (4 ^ 18)] at this
    exact this
  have h4 := lt_mul_r h3 (pw_pos 15 (by decide) n)
  rw [show 4 ^ n * 4 ^ n = 16 ^ n by rw [← pw_mul]]
  exact Nat.lt_of_lt_of_le h4 h2

theorem sw_sumN (a x : Nat → Nat) (hx : ∀ i, x i ≤ 1) : ∀ n,
    sw a (fun i => Nat.beq (x i) 1) n = sumN (fun i => x i * a i) n
  | 0 => rfl
  | n + 1 => by
    show sw a (fun i => Nat.beq (x i) 1) n + cond (Nat.beq (x n) 1) (a n) 0 = sumN (fun i => x i * a i) n + x n * a n
    rw [sw_sumN a x hx n]
    have h := hx n
    generalize x n = c at h ⊢
    match c, h with
    | 0, _ => show _ + 0 = _ + 0 * a n; rw [Nat.zero_mul]
    | 1, _ => show _ + a n = _ + 1 * a n; rw [Nat.one_mul]
    | c + 2, h => exact absurd h (fun q => Nat.not_succ_le_zero c (Nat.le_of_succ_le_succ q))

theorem cnt_sumN (x : Nat → Nat) (hx : ∀ i, x i ≤ 1) : ∀ n, cntB (fun i => Nat.beq (x i) 1) n = sumN x n
  | 0 => rfl
  | n + 1 => by
    show cntB (fun i => Nat.beq (x i) 1) n + cond (Nat.beq (x n) 1) 1 0 = sumN x n + x n
    rw [cnt_sumN x hx n]
    have h := hx n
    generalize x n = c at h ⊢
    match c, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | c + 2, h => exact absurd h (fun q => Nat.not_succ_le_zero c (Nat.le_of_succ_le_succ q))

/-- **w65zs_23**: the stronger form (size 2 or 3 mod 4). -/
theorem w65zs_23 (t n : Nat) (w : Nat → Nat → Nat) (hn : 500 * (t + 1) ≤ n) :
    Exists fun z : Nat → Bool => zsq w t n z ∧ (md 4 (cntB z n) = 2 ∨ md 4 (cntB z n) = 3) := by
  obtain ⟨x, hx1, hx2, hx3⟩ := LibAccZs4Lin.zs4_lin t (fun i g => w g i) n (arith t n hn)
  refine ⟨fun i => Nat.beq (x i) 1, fun g hg => ?_, ?_⟩
  · rw [sw_sumN (w g) x hx1 n]; exact hx2 g hg
  · rw [cnt_sumN x hx1 n]; exact hx3

/-- **w65zs**: the round-871 statement holds with C = 500. -/
theorem w65zs : W65zs := ⟨500, fun t n w hn => by
  obtain ⟨z, hz, h23⟩ := w65zs_23 t n w hn
  refine ⟨z, hz, fun h0 => ?_⟩
  cases h23 with
  | inl h => rw [h0] at h; exact Nat.noConfusion h
  | inr h => rw [h0] at h; exact Nat.noConfusion h⟩

end LibAccW65ZsPf

#print axioms LibAccW65ZsPf.w65zs
#print axioms LibAccW65ZsPf.w65zs_23
#print axioms LibAccW65ZsPf.arith
#print axioms LibAccW65ZsPf.c500
#print axioms LibAccW65ZsPf.pw_add
#print axioms LibAccW65ZsPf.pw_mul
#print axioms LibAccW65ZsPf.pw_pw
#print axioms LibAccW65ZsPf.pw_le
#print axioms LibAccW65ZsPf.pw_pos
#print axioms LibAccW65ZsPf.lt_mul_r
#print axioms LibAccW65ZsPf.sw_sumN
#print axioms LibAccW65ZsPf.cnt_sumN
