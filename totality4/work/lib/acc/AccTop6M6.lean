/-
  lib/acc/AccTop6M6.lean — T46 shared library, P vs NP cell 5' (round 679). **The count mod 6 does not help a MOD_6
  top gate.** If a function h3 of the MOD_6 top value and of the count mod 6 computes bit 1 of the count, then: on
  free inputs grouped by weight residue there are fewer than 11 of them (top6_m6, by AccZ6Zs12.zs12); the same for
  weight lists (list_m6), single-variable gates (gates_m6), and depth-2 circuits with a free mask seen at most once by
  every bottom gate (circ_m6).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6CP
import lib.acc.AccZ6Zs12
namespace LibAccTop6M6
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6 (tot ws sel6 md6_shift)
open LibAccTop6P (flip2)
open LibAccTop6L (wz cl cl_tot kf real6)
open LibAccTop6G (tsum asum dl dl_len tsum_eq)
open LibAccTop6C (ce topsum Gate restrict fill fill_len cnt_fill)
open LibMod (md)

theorem m12 (K : Nat) (h : md 12 K = 6) : md 4 K = 2 ∧ md 6 K = 0 := by
  have hs := LibMod.spec 12 K
  rw [h] at hs
  generalize LibMod.dv 12 K = q at hs
  rw [hs]
  exact ⟨(LibMod.md_unique (q := 3 * q + 1) (show 2 < 4 by decide) (by lib_nat)).1,
    (LibMod.md_unique (q := 2 * q + 1) (show 0 < 6 by decide) (by lib_nat)).1⟩

theorem top6_m6 (c0 c1 c2 c3 c4 c5 base cnt0 : Nat) (h3 : Nat → Nat → Bool)
    (H : ∀ k0 k1 k2 k3 k4 k5, k0 ≤ c0 → k1 ≤ c1 → k2 ≤ c2 → k3 ≤ c3 → k4 ≤ c4 → k5 ≤ c5 →
      h3 (md 6 (base + ws k0 k1 k2 k3 k4 k5)) (md 6 (cnt0 + tot k0 k1 k2 k3 k4 k5))
        = bit1 (cnt0 + tot k0 k1 k2 k3 k4 k5)) :
    tot c0 c1 c2 c3 c4 c5 < 11 := by
  cases Nat.lt_or_ge (tot c0 c1 c2 c3 c4 c5) 11 with
  | inl hl => exact hl
  | inr hge =>
    exfalso
    obtain ⟨a0, a1, a2, a3, a4, a5, ha0, ha1, ha2, ha3, ha4, ha5, hat⟩ := sel6 _ _ _ _ _ _ 11 hge
    obtain ⟨k0, k1, k2, k3, k4, k5, hk0, hk1, hk2, hk3, hk4, hk5, hz, hs⟩ := LibAccZ6Zs12.zs12 a0 a1 a2 a3 a4 a5 hat
    have hz' : md 6 (ws k0 k1 k2 k3 k4 k5) = 0 := by
      rw [← LibNatMod.mod_eq_md (Nat.succ_pos 5)]; exact hz
    have hs' : md 12 (tot k0 k1 k2 k3 k4 k5) = 6 := by
      rw [← LibNatMod.mod_eq_md (Nat.succ_pos 11)]; exact hs
    obtain ⟨h4, h6⟩ := m12 _ hs'
    have b0 := H 0 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have b1 := H k0 k1 k2 k3 k4 k5 (Nat.le_trans hk0 ha0) (Nat.le_trans hk1 ha1) (Nat.le_trans hk2 ha2)
      (Nat.le_trans hk3 ha3) (Nat.le_trans hk4 ha4) (Nat.le_trans hk5 ha5)
    have z1 : ws 0 0 0 0 0 0 = 0 := rfl
    have z2 : tot 0 0 0 0 0 0 = 0 := rfl
    rw [z1, z2, Nat.add_zero, Nat.add_zero] at b0
    rw [md6_shift _ _ hz', md6_shift _ _ h6, b0] at b1
    exact flip2 cnt0 _ h4 b1.symm

theorem list_m6 (D : List Nat) (base cnt0 : Nat) (h3 : Nat → Nat → Bool)
    (H : ∀ z : List Bool, z.length = D.length → h3 (md 6 (base + wz D z)) (md 6 (cnt0 + cnt z)) = bit1 (cnt0 + cnt z)) :
    D.length < 11 := by
  rw [← cl_tot D]
  apply top6_m6 _ _ _ _ _ _ base cnt0 h3
  intro k0 k1 k2 k3 k4 k5 h0 h1 h2' h3' h4 h5
  have hk : ∀ i, i < 6 → kf k0 k1 k2 k3 k4 k5 i ≤ cl D i := by
    intro i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2'
    | 3, _ => exact h3'
    | 4, _ => exact h4
    | 5, _ => exact h5
    | q + 6, h6 => exact absurd h6 (Nat.not_lt_of_le (Nat.le_add_left 6 q))
  obtain ⟨z, hzl, hzw, hzc⟩ := real6 D _ hk
  have e := H z hzl
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  rw [← LibMod.md_add_r h6 base, hzw, LibMod.md_add_r h6, hzc] at e
  exact e

theorem gates_m6 (t cnt0 : Nat) (G : List (Nat × Nat × Nat)) (h3 : Nat → Nat → Bool)
    (H : ∀ z : List Bool, z.length = t → h3 (md 6 (tsum z G)) (md 6 (cnt0 + cnt z)) = bit1 (cnt0 + cnt z)) : t < 11 := by
  have hl := list_m6 (dl t G) (asum G) cnt0 h3 (fun z hz => by
    rw [dl_len] at hz
    rw [← tsum_eq t z hz G]; exact H z hz)
  rw [dl_len] at hl; exact hl

/-- **Output reading the MOD_6 top value and the count mod 6: a free mask seen at most once by every bottom gate has
    fewer than 11 free positions** (the hypothesis is only needed on inputs vanishing outside the mask). -/
theorem circ_m6 (C : List Gate) (h3 : Nat → Nat → Bool) (m : List Bool)
    (hC : ∀ z : List Bool, z.length = cnt m →
      h3 (md 6 (topsum (fill m z) C)) (md 6 (cnt (fill m z))) = bit1 (cnt (fill m z)))
    (hce : ∀ g, g ∈ C → ce m g.1 ≤ 1) : cnt m < 11 := by
  obtain ⟨G, hG⟩ := restrict m (cnt m) rfl C hce
  apply gates_m6 (cnt m) 0 G h3
  intro z hz
  rw [← hG z hz, Nat.zero_add, ← cnt_fill m z hz]
  exact hC z hz

end LibAccTop6M6

#print axioms LibAccTop6M6.m12
#print axioms LibAccTop6M6.top6_m6
#print axioms LibAccTop6M6.list_m6
#print axioms LibAccTop6M6.gates_m6
#print axioms LibAccTop6M6.circ_m6
