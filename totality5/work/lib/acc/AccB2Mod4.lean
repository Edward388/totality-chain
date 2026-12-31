/-
  lib/acc/AccB2Mod4.lean — T46 shared library, P vs NP cell 5' (round 647). **Sharpness of the modulus condition in
  b2_forms / b2_forms6: a single MOD_4 gate computes the second count bit.** The all-ones form mod 4 determines
  bit 1 of the input count (b2_mod4), so the linear lower bounds for moduli 3 and 6 cannot hold for moduli divisible
  by 4. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Forms
namespace LibAccB2Mod4
set_option autoImplicit false
open LibAccEisRun (cnt lf)
open LibAccB2Forms (bit1)
open LibMod (md)

theorem bit1_add4 (k : Nat) : ∀ q, bit1 (4 * q + k) = bit1 k
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
    rw [show 4 * (q + 1) + k = (4 * q + k) + 4 by lib_nat]
    show bit1 (4 * q + k) = bit1 k
    exact bit1_add4 k q

theorem bit1_md (c : Nat) : bit1 (md 4 c) = bit1 c := by
  have hs := LibMod.spec 4 c
  have h := bit1_add4 (md 4 c) (LibMod.dv 4 c)
  rw [← hs] at h
  exact h.symm

theorem lf_one : ∀ x : List Bool, lf (fun _ => 1) x = cnt x
  | [] => rfl
  | b :: w => by
    show cond b 1 0 + lf (fun _ => 1) w = cond b 1 0 + cnt w
    rw [lf_one w]

/-- **One MOD_4 gate (all weights 1, output table bit1) computes the second count bit.** -/
theorem b2_mod4 (x : List Bool) : bit1 (md 4 (lf (fun _ => 1) x)) = bit1 (cnt x) := by
  rw [lf_one, bit1_md]

/-- In particular, one form mod 4 separates b2: the hypothesis of the mod 3 / mod 6 theorems with modulus 4 and r = 1. -/
theorem b2_mod4_sep (x y : List Bool) (h : md 4 (lf (fun _ => 1) x) = md 4 (lf (fun _ => 1) y)) :
    bit1 (cnt x) = bit1 (cnt y) := by
  rw [← b2_mod4 x, ← b2_mod4 y, h]

end LibAccB2Mod4

#print axioms LibAccB2Mod4.bit1_add4
#print axioms LibAccB2Mod4.bit1_md
#print axioms LibAccB2Mod4.lf_one
#print axioms LibAccB2Mod4.b2_mod4
#print axioms LibAccB2Mod4.b2_mod4_sep
