/-
  lib/acc/AccTop6WireC.lean — T46 shared library, P vs NP cell 5' (round 665). **Closed form of the small-gate wire
  bound.** A depth-2 MOD_6 circuit (MOD_6 top table, repetition-free supports, bottom fan-in at most D, W wires)
  computing bit 1 of the input count on n inputs has n * n <= 36 * D * W + 17 * n (wire_cor), obtained from
  AccTop6Wire.wire_bound with d + 1 = n / 18.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Wire
namespace LibAccTop6WireC
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (topsum Gate)
open LibAccTop6W (ndS)
open LibAccTop6Wire (wires wire_bound)
open LibAccTop6 (le_cancel)
open LibMod (md)

/-- Every n lies in a block [18k, 18k + 17]. -/
theorem split18 : ∀ n : Nat, ∃ k, 18 * k ≤ n ∧ n ≤ 18 * k + 17
  | 0 => ⟨0, Nat.le_refl _, Nat.zero_le _⟩
  | n + 1 => by
    obtain ⟨k, h1, h2⟩ := split18 n
    cases Nat.lt_or_ge n (18 * k + 17) with
    | inl hl => exact ⟨k, Nat.le_trans h1 (Nat.le_succ n), Nat.succ_le_of_lt hl⟩
    | inr hg =>
      refine ⟨k + 1, ?_, ?_⟩
      · show 18 * k + 18 ≤ n + 1
        exact Nat.succ_le_succ hg
      · show n + 1 ≤ 18 * k + 18 + 17
        exact Nat.le_trans (Nat.succ_le_succ h2) (by
          show 18 * k + 17 + 1 ≤ 18 * k + 18 + 17
          exact Nat.add_le_add_left (show 17 + 1 ≤ 18 + 17 by decide) _)

/-- Arithmetic core: from k n <= 9 k^2 + E and 18 k <= n <= 18 k + 17, n^2 <= 36 E + 17 n. -/
theorem arith (k n E : Nat) (hw : k * n ≤ 9 * k * k + E) (h1 : 18 * k ≤ n) (h2 : n ≤ 18 * k + 17) :
    n * n ≤ 36 * E + 17 * n := by
  have hq : 2 * (9 * k * k) ≤ k * n := by
    have : 2 * (9 * k * k) = k * (18 * k) := by lib_nat
    rw [this]; exact Nat.mul_le_mul_left k h1
  have hA : k * n + k * n ≤ k * n + 2 * E := by
    have h3 : 2 * (k * n) ≤ 2 * (9 * k * k) + 2 * E := by
      have := Nat.mul_le_mul_left 2 hw
      rw [Nat.left_distrib] at this; exact this
    have h4 : 2 * (9 * k * k) + 2 * E ≤ k * n + 2 * E := Nat.add_le_add_right hq _
    have e : k * n + k * n = 2 * (k * n) := by lib_nat
    rw [e]; exact Nat.le_trans h3 h4
  have hB : k * n ≤ 2 * E := le_cancel _ _ _ hA
  have hC : n * n ≤ (18 * k + 17) * n := Nat.mul_le_mul_right n h2
  have e2 : (18 * k + 17) * n = 18 * (k * n) + 17 * n := by lib_nat
  rw [e2] at hC
  refine Nat.le_trans hC (Nat.add_le_add_right ?_ _)
  have := Nat.mul_le_mul_left 18 hB
  have e3 : 18 * (2 * E) = 36 * E := by lib_nat
  rw [e3] at this; exact this

/-- **n^2 <= 36 D W + 17 n for depth-2 MOD_6 circuits with bottom fan-in <= D computing bit 1 of the count.** -/
theorem wire_cor (n D : Nat) (C : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x C)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) (hD : ∀ g, g ∈ C → g.1.length ≤ D) :
    n * n ≤ 36 * (D * wires C) + 17 * n := by
  obtain ⟨k, h1, h2⟩ := split18 n
  cases k with
  | zero =>
    have hn : n ≤ 17 := h2
    exact Nat.le_trans (Nat.mul_le_mul_right n hn) (Nat.le_add_left _ _)
  | succ d =>
    exact arith (d + 1) n (D * wires C) (wire_bound n d D C h hC hS hD) h1 h2

end LibAccTop6WireC

#print axioms LibAccTop6WireC.split18
#print axioms LibAccTop6WireC.arith
#print axioms LibAccTop6WireC.wire_cor
