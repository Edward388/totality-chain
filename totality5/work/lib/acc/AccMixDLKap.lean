/-
  lib/acc/AccMixDLKap.lean — T46 shared library, P vs NP cell 5' (round 821, W65' step (i)). **Iterated differences of
  a MOD_6 gate as kap, and zero weights.** DL with a zero step vanishes (DL_zero). With steps in {1, 2, 4, 5} and a
  period-6 g, DL ws g 0 = kap g (#1) (#2) (#4) (#5) (DL_kap, via AccMixDiff.DL_reduce and AccMixPow.Red_pow). For a gate
  h o (mod 6), the function is period 6 (per6_md). So a gate's F_2 coefficient on a set L (AccMixCoef.subXL_gate at the
  all-false point) is kap of the weight counts on L when every weight on L is in {1, 2, 4, 5}, and false when some
  weight on L is 0. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTripSplit
namespace LibAccMixDLKap
set_option autoImplicit false
open LibMod (md)
open LibAccMixCoef (DL)
open LibAccMixDiff (Per6 cntW DL_reduce)
open LibAccMixPow (Red_pow)
open LibAccMixWin (Nof)
open LibAccMixWindow (Off kap)

theorem xor_self' (b : Bool) : xor b b = false := by cases b <;> rfl

/-- **A zero step kills the iterated difference.** -/
theorem DL_zero (g : Nat → Bool) : ∀ (ws : List Nat), 0 ∈ ws → ∀ v, DL ws g v = false
  | [], h, _ => by cases h
  | w :: ws, h, v => by
    show xor (DL ws g v) (DL ws g (v + w)) = false
    cases h with
    | head => exact xor_self' _
    | tail _ h' => rw [DL_zero g ws h' v, DL_zero g ws h' (v + w)]; rfl

/-- **Iterated differences with steps in {1, 2, 4, 5} as kap.** -/
theorem DL_kap (g : Nat → Bool) (hg : Per6 g) (ws : List Nat) (hw : ∀ x, x ∈ ws → x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5) :
    DL ws g 0 = kap g (cntW 1 ws) (cntW 2 ws) (cntW 4 ws) (cntW 5 ws) := by
  rw [DL_reduce g hg ws hw 0, Red_pow]
  show _ = LibAccMixDiff.Dpow 1 (cntW 1 ws + cntW 5 ws + 2 * (cntW 2 ws + cntW 4 ws)) g (4 * cntW 4 ws + 5 * cntW 5 ws)
  have e : 0 + (5 * cntW 5 ws + 4 * cntW 4 ws) = 4 * cntW 4 ws + 5 * cntW 5 ws := by
    generalize cntW 5 ws = a; generalize cntW 4 ws = b; lib_nat
  rw [e]

/-- A gate function read mod 6 has period 6. -/
theorem per6_md (h : Nat → Bool) : Per6 (fun v => h (md 6 v)) := fun v => by
  show h (md 6 (v + 6)) = h (md 6 v)
  rw [← LibMod.md_add_r (Nat.succ_pos 5) v 6]
  rfl

end LibAccMixDLKap

#print axioms LibAccMixDLKap.xor_self'
#print axioms LibAccMixDLKap.DL_zero
#print axioms LibAccMixDLKap.DL_kap
#print axioms LibAccMixDLKap.per6_md
