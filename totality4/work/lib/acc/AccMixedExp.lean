import lib.acc.AccMixedMain
/-
  lib/acc/AccMixedExp.lean — T46 shared library, P vs NP cell 5' (round 322, walls W50 / W50a). Exponential form of
  AccMixedMain: binomial lower bounds by Pascal (ch_mono, ch_mid: 2^k ≤ C(2k, k), ch_lb: 2^k ≤ C(2k + d, k)), and
  mixed_exp: a mixed depth-2 MOD_6 formula (ComputesM) with s gates, s < 2 · 3^k, computing MOD_5 on
  n ≥ (2s + 3^k) · 4 (2b + 8) bits satisfies 2^(b+1) ≤ (s + 1)^2 + 1. With 3^k ≤ 3s/2 + 1 this gives s = Ω(n / log n).
    pw2, pw2_le, ch_mono, ch_mono_add, ch_mid, ch_lb, ch5_exp, mixed_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMixedExp
open LibMod
open LibAccWalshCount5 (ch ch_zero)
open LibAccFormTab (ch5)
open LibAccTriple (ComputesM)
open LibAccMixedCW (okK)
open LibAccLucasT (pw3)
open LibAccMixedWin (computes_restrict)
open LibAccMixedMain (mixed_main)

def pw2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pw2 k

theorem pw2_le (a : Nat) : ∀ d, pw2 a ≤ pw2 (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show pw2 a ≤ 2 * pw2 (a + d)
    have h := pw2_le a d
    exact Nat.le_trans h (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)

theorem ch_mono (n : Nat) : ∀ k, ch n k ≤ ch (n + 1) k
  | 0 => by rw [ch_zero, ch_zero]; exact Nat.le_refl 1
  | k + 1 => by
    show ch n (k + 1) ≤ ch n k + ch n (k + 1)
    exact Nat.le_add_left _ _

theorem ch_mono_add (n k : Nat) : ∀ d, ch n k ≤ ch (n + d) k
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (ch_mono_add n k d) (ch_mono (n + d) k)

/-- **2^k ≤ C(2k, k).** -/
theorem ch_mid : ∀ k, pw2 k ≤ ch (k + k) k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [show k + 1 + (k + 1) = (k + k + 1) + 1 by lib_nat]
    show 2 * pw2 k ≤ ch (k + k + 1) k + (ch (k + k) k + ch (k + k) (k + 1))
    have h1 := ch_mono (k + k) k
    have h2 := ch_mid k
    have e : 2 * pw2 k ≤ ch (k + k) k + ch (k + k) k := by
      rw [Nat.two_mul]; exact Nat.add_le_add h2 h2
    exact Nat.le_trans e (Nat.add_le_add h1 (Nat.le_add_right _ _))

theorem ch_lb (k d : Nat) : pw2 k ≤ ch (k + k + d) k := Nat.le_trans (ch_mid k) (ch_mono_add _ _ d)

/-- ch5 at n = 2b + 8 forces 2^(b+1) ≤ s^2 + 1. -/
theorem ch5_exp (b s : Nat) (h : ch5 (b + 2 + 2 + b + 4) b s) : pw2 (b + 1) ≤ s * s + 1 := by
  match h with
  | .inl h1 =>
    have l := ch_lb (b + 1) 6
    rw [show b + 1 + (b + 1) + 6 = b + 2 + 2 + b + 4 by lib_nat] at l
    exact Nat.le_trans l h1
  | .inr (.inl h2) =>
    have l := ch_lb (b + 1 + 1) 4
    rw [show b + 1 + 1 + (b + 1 + 1) + 4 = b + 2 + 2 + b + 4 by lib_nat] at l
    exact Nat.le_trans (Nat.le_trans (pw2_le (b + 1) 1) l) h2
  | .inr (.inr (.inl h3)) =>
    have l := ch_lb (b + 2 + 1) 2
    rw [show b + 2 + 1 + (b + 2 + 1) + 2 = b + 2 + 2 + b + 4 by lib_nat] at l
    have m := pw2_le (b + 1) 2
    rw [show b + 1 + 2 = b + 2 + 1 by lib_nat] at m
    exact Nat.le_trans (Nat.le_trans m l) h3
  | .inr (.inr (.inr h4)) =>
    have l := ch_lb (b + 3 + 1) 0
    rw [show b + 3 + 1 + (b + 3 + 1) + 0 = b + 2 + 2 + b + 4 by lib_nat] at l
    have m := pw2_le (b + 1) 3
    rw [show b + 1 + 3 = b + 3 + 1 by lib_nat] at m
    exact Nat.le_trans (Nat.le_trans m l) h4

/-- **Main exponential bound (cell 5', walls W50/W50a): a mixed depth-2 MOD_6 formula (MOD_2/MOD_3/MOD_6 bottom
  gates without shifts, top accepting set {0}) with s < 2 · 3^k gates computing MOD_5 on n ≥ (2s + 3^k) · 4 (2b + 8)
  bits satisfies 2^(b+1) ≤ (s + 1)^2 + 1.** -/
theorem mixed_exp (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k n b w0 : Nat) (hk : okK Gs)
    (hs : Gs.length < 2 * pw3 k) (hn : (2 * Gs.length + pw3 k) * (4 * (b + 2 + 2 + b + 4)) ≤ n)
    (hf : ComputesM n w0 Gs) : pw2 (b + 1) ≤ (Gs.length + 1) * (Gs.length + 1) + 1 :=
  ch5_exp b (Gs.length + 1)
    (mixed_main Gs k (4 * (b + 2 + 2 + b + 4)) w0 (b + 2) b hk hs (Nat.le_refl _)
      (computes_restrict n _ w0 Gs hn hf))

end LibAccMixedExp

#print axioms LibAccMixedExp.pw2_le
#print axioms LibAccMixedExp.ch_mono
#print axioms LibAccMixedExp.ch_mono_add
#print axioms LibAccMixedExp.ch_mid
#print axioms LibAccMixedExp.ch_lb
#print axioms LibAccMixedExp.ch5_exp
#print axioms LibAccMixedExp.mixed_exp
