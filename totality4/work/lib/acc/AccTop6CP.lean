/-
  lib/acc/AccTop6CP.lean — T46 shared library, P vs NP cell 5' (round 670). **Parity advice in the depth-2 circuit
  model.** The three reductions of rounds 655, 656 and 659 (weight lists, single-free-input gates, circuits with a
  free mask) redone for an output h2 (top value mod 6) (count mod 2): a free mask seen at most once by every bottom
  gate has fewer than 11 free positions (circ_par), on top of AccTop6P.top6_par.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6C
import lib.acc.AccTop6P
namespace LibAccTop6CP
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6L (wz cl cl_tot kf real6)
open LibAccTop6G (tsum asum dl dl_len tsum_eq)
open LibAccTop6C (ce topsum Gate restrict fill fill_len cnt_fill)
open LibAccTop6P (top6_par)
open LibMod (md)

theorem list_par (D : List Nat) (base cnt0 : Nat) (h2 : Nat → Nat → Bool)
    (H : ∀ z : List Bool, z.length = D.length → h2 (md 6 (base + wz D z)) (md 2 (cnt0 + cnt z)) = bit1 (cnt0 + cnt z)) :
    D.length < 11 := by
  rw [← cl_tot D]
  apply top6_par _ _ _ _ _ _ base cnt0 h2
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

theorem gates_par (t cnt0 : Nat) (G : List (Nat × Nat × Nat)) (h2 : Nat → Nat → Bool)
    (H : ∀ z : List Bool, z.length = t → h2 (md 6 (tsum z G)) (md 2 (cnt0 + cnt z)) = bit1 (cnt0 + cnt z)) : t < 11 := by
  have hl := list_par (dl t G) (asum G) cnt0 h2 (fun z hz => by
    rw [dl_len] at hz
    rw [← tsum_eq t z hz G]; exact H z hz)
  rw [dl_len] at hl; exact hl

/-- **A depth-2 MOD_6 circuit whose output reads the top value and the count parity: a free mask seen at most once by
    every bottom gate has fewer than 11 free positions.** -/
theorem circ_par (n : Nat) (C : List Gate) (h2 : Nat → Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h2 (md 6 (topsum x C)) (md 2 (cnt x)) = bit1 (cnt x))
    (m : List Bool) (hm : m.length = n) (hce : ∀ g, g ∈ C → ce m g.1 ≤ 1) : cnt m < 11 := by
  obtain ⟨G, hG⟩ := restrict m (cnt m) rfl C hce
  apply gates_par (cnt m) 0 G h2
  intro z hz
  rw [← hG z hz, Nat.zero_add, ← cnt_fill m z hz]
  exact hC (fill m z) (by rw [fill_len, hm])

end LibAccTop6CP

#print axioms LibAccTop6CP.list_par
#print axioms LibAccTop6CP.gates_par
#print axioms LibAccTop6CP.circ_par
