/-
  lib/acc/AccTop6OddL.lean — T46 shared library, P vs NP cell 5' (round 675). **Odd count increments for weight lists
  and single-variable gates.** The forms of AccTop6CP.list_par and gates_par in which each free variable adds
  2 s + 1 to the count (list_odd, gates_odd): fewer than 11 free variables. These are the targets of the triple
  restriction of round 674 (s = 1: each variable is a triple of inputs of equal large-gate weight).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Odd
import lib.acc.AccTop6CP
namespace LibAccTop6OddL
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6L (wz cl cl_tot kf real6)
open LibAccTop6G (tsum asum dl dl_len tsum_eq)
open LibAccTop6Odd (top6_odd)
open LibMod (md)

theorem list_odd (s : Nat) (D : List Nat) (base cnt0 : Nat) (h2 : Nat → Nat → Bool)
    (H : ∀ z : List Bool, z.length = D.length →
      h2 (md 6 (base + wz D z)) (md 2 (cnt0 + (2 * s + 1) * cnt z)) = bit1 (cnt0 + (2 * s + 1) * cnt z)) :
    D.length < 11 := by
  rw [← cl_tot D]
  apply top6_odd s _ _ _ _ _ _ base cnt0 h2
  intro k0 k1 k2 k3 k4 k5 h0 h1 h2' h3 h4 h5
  have hk : ∀ i, i < 6 → kf k0 k1 k2 k3 k4 k5 i ≤ cl D i := by
    intro i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2'
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | q + 6, h6 => exact absurd h6 (Nat.not_lt_of_le (Nat.le_add_left 6 q))
  obtain ⟨z, hzl, hzw, hzc⟩ := real6 D _ hk
  have e := H z hzl
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  rw [← LibMod.md_add_r h6 base, hzw, LibMod.md_add_r h6, hzc] at e
  exact e

theorem gates_odd (s t cnt0 : Nat) (G : List (Nat × Nat × Nat)) (h2 : Nat → Nat → Bool)
    (H : ∀ z : List Bool, z.length = t →
      h2 (md 6 (tsum z G)) (md 2 (cnt0 + (2 * s + 1) * cnt z)) = bit1 (cnt0 + (2 * s + 1) * cnt z)) : t < 11 := by
  have hl := list_odd s (dl t G) (asum G) cnt0 h2 (fun z hz => by
    rw [dl_len] at hz
    rw [← tsum_eq t z hz G]; exact H z hz)
  rw [dl_len] at hl; exact hl

end LibAccTop6OddL

#print axioms LibAccTop6OddL.list_odd
#print axioms LibAccTop6OddL.gates_odd
