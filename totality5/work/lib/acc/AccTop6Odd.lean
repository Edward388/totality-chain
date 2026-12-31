/-
  lib/acc/AccTop6Odd.lean — T46 shared library, P vs NP cell 5' (round 673). **Odd count increments.** The form of
  AccTop6P.top6_par in which each free variable adds an odd number 2 s + 1 to the count (a block of odd size switched
  on as a whole): a function of the MOD_6 top value and the count parity cannot compute bit 1 of the count on 11 or
  more free variables (top6_odd). Key step: an odd multiple of a number that is 2 mod 4 is 2 mod 4 (odd_mul2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6P
namespace LibAccTop6Odd
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccTop6 (tot ws sel6 md6_shift)
open LibAccTop6P (flip2 par2)
open LibMod (md)

theorem odd_mul2 (s T : Nat) (hT : md 4 T = 2) : md 4 ((2 * s + 1) * T) = 2 := by
  have hs := LibMod.spec 4 T
  rw [hT] at hs
  generalize LibMod.dv 4 T = D at hs
  rw [hs]
  exact (LibMod.md_unique (q := 2 * s * D + s + D) (show 2 < 4 by decide) (by lib_nat)).1

/-- **Eleven free variables with odd count increments defeat any function of the MOD_6 top value and the count
    parity for the second count bit.** -/
theorem top6_odd (s c0 c1 c2 c3 c4 c5 base cnt0 : Nat) (h2 : Nat → Nat → Bool)
    (H : ∀ k0 k1 k2 k3 k4 k5, k0 ≤ c0 → k1 ≤ c1 → k2 ≤ c2 → k3 ≤ c3 → k4 ≤ c4 → k5 ≤ c5 →
      h2 (md 6 (base + ws k0 k1 k2 k3 k4 k5)) (md 2 (cnt0 + (2 * s + 1) * tot k0 k1 k2 k3 k4 k5))
        = bit1 (cnt0 + (2 * s + 1) * tot k0 k1 k2 k3 k4 k5)) :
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
    have hK := odd_mul2 s _ hs'
    have b0 := H 0 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have b1 := H k0 k1 k2 k3 k4 k5 (Nat.le_trans hk0 ha0) (Nat.le_trans hk1 ha1) (Nat.le_trans hk2 ha2)
      (Nat.le_trans hk3 ha3) (Nat.le_trans hk4 ha4) (Nat.le_trans hk5 ha5)
    have z1 : ws 0 0 0 0 0 0 = 0 := rfl
    have z2 : tot 0 0 0 0 0 0 = 0 := rfl
    rw [z1, z2, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at b0
    rw [md6_shift _ _ hz', par2 _ _ hK, b0] at b1
    exact flip2 cnt0 _ hK b1.symm

end LibAccTop6Odd

#print axioms LibAccTop6Odd.odd_mul2
#print axioms LibAccTop6Odd.top6_odd
