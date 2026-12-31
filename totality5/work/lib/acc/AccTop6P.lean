/-
  lib/acc/AccTop6P.lean — T46 shared library, P vs NP cell 5' (round 669). **Parity advice does not help a MOD_6 top
  gate compute the second count bit.** If a function h2 of the MOD_6 top value and of the parity of the count computes
  bit 1 of the count on free inputs grouped by weight residue (c_i inputs of weight i mod 6), then there are fewer
  than 11 of them (top6_par): a zero-sum sub-multiset of size 2 mod 4 (AccZ6Zs11.zs11) keeps the top value and the
  parity and flips bit 1.
  Lean 4 core only, proofs by hand and by decide, no axioms.
-/
import lib.acc.AccTop6
import lib.acc.AccZ6Zs11
namespace LibAccTop6P
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccZ6Zs7 (anyR allR anyR_spec allR_spec)
open LibAccTop6 (tot ws sel6 bit1_red bit1_red0 ne_of_bne md6_shift le_cancel)
open LibMod (md)

def chk2 : Bool := allR 4 fun a => bit1 (a + 2) != bit1 a

theorem chk2_true : chk2 = true := by decide

/-- A shift by K = 2 mod 4 flips bit 1. -/
theorem flip2 (a K : Nat) (hK : md 4 K = 2) : bit1 (a + K) ≠ bit1 a := by
  have ha : md 4 a < 4 := LibMod.md_lt (Nat.succ_pos 3) a
  have e1 : bit1 (a + K) = bit1 (md 4 a + 2) := by
    have := bit1_red a 0 K
    rw [Nat.add_zero, Nat.add_zero, hK] at this; exact this
  have e2 : bit1 a = bit1 (md 4 a) := by
    have := bit1_red0 a 0
    rw [Nat.add_zero, Nat.add_zero] at this; exact this
  rw [e1, e2]
  exact ne_of_bne _ _ (allR_spec _ _ chk2_true (md 4 a) ha)

/-- A shift by K = 2 mod 4 keeps the parity. -/
theorem par2 (a K : Nat) (hK : md 4 K = 2) : md 2 (a + K) = md 2 a := by
  have hs := LibMod.spec 4 K
  have h0 : md 2 K = 0 := by
    rw [hK] at hs
    generalize LibMod.dv 4 K = D at hs
    apply LibMod.md_zero_of_dvd (Nat.succ_pos 1)
    exact ⟨2 * D + 1, by rw [hs]; lib_nat⟩
  rw [← LibMod.md_add_r (Nat.succ_pos 1) a K, h0, Nat.add_zero]

/-- **Eleven free inputs (grouped by weight residue) defeat any function of the MOD_6 top value and the count parity
    for the second count bit.** -/
theorem top6_par (c0 c1 c2 c3 c4 c5 base cnt0 : Nat) (h2 : Nat → Nat → Bool)
    (H : ∀ k0 k1 k2 k3 k4 k5, k0 ≤ c0 → k1 ≤ c1 → k2 ≤ c2 → k3 ≤ c3 → k4 ≤ c4 → k5 ≤ c5 →
      h2 (md 6 (base + ws k0 k1 k2 k3 k4 k5)) (md 2 (cnt0 + tot k0 k1 k2 k3 k4 k5))
        = bit1 (cnt0 + tot k0 k1 k2 k3 k4 k5)) :
    tot c0 c1 c2 c3 c4 c5 < 11 := by
  cases Nat.lt_or_ge (tot c0 c1 c2 c3 c4 c5) 11 with
  | inl hl => exact hl
  | inr hge =>
    exfalso
    obtain ⟨a0, a1, a2, a3, a4, a5, ha0, ha1, ha2, ha3, ha4, ha5, hat⟩ := sel6 _ _ _ _ _ _ 11 hge
    obtain ⟨k0, k1, k2, k3, k4, k5, hk0, hk1, hk2, hk3, hk4, hk5, hz, hs⟩ := LibAccZ6Zs11.zs11 a0 a1 a2 a3 a4 a5 hat
    have hz' : md 6 (ws k0 k1 k2 k3 k4 k5) = 0 := by
      rw [← LibNatMod.mod_eq_md (Nat.succ_pos 5)]; exact hz
    have hs' : md 4 (tot k0 k1 k2 k3 k4 k5) = 2 := by
      rw [← LibNatMod.mod_eq_md (Nat.succ_pos 3)]; exact hs
    have b0 := H 0 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have b1 := H k0 k1 k2 k3 k4 k5 (Nat.le_trans hk0 ha0) (Nat.le_trans hk1 ha1) (Nat.le_trans hk2 ha2)
      (Nat.le_trans hk3 ha3) (Nat.le_trans hk4 ha4) (Nat.le_trans hk5 ha5)
    have z1 : ws 0 0 0 0 0 0 = 0 := rfl
    have z2 : tot 0 0 0 0 0 0 = 0 := rfl
    rw [z1, z2, Nat.add_zero, Nat.add_zero] at b0
    rw [md6_shift _ _ hz', par2 _ _ hs', b0] at b1
    exact flip2 cnt0 _ hs' b1.symm

end LibAccTop6P

#print axioms LibAccTop6P.chk2
#print axioms LibAccTop6P.chk2_true
#print axioms LibAccTop6P.flip2
#print axioms LibAccTop6P.par2
#print axioms LibAccTop6P.top6_par
