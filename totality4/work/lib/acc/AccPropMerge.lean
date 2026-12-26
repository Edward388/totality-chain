/-
  lib/acc/AccPropMerge.lean — T46 shared library, P vs NP cell 5' (round 894, route m1 of W65). **Gates with
  proportional weight rows read the same residue.** If a' e = c * a e mod 6 for every position below n, then
  md 6 (sw a' y n) = md 6 (c * sw a y n) (sw_prop), so the gate h' on row a' is the gate fun v => h' (md 6 (c * v)) on
  row a (gate_prop), and the XOR of a gate on a and a gate on a' is one gate on a (merge_prop). A partner gate whose
  weights are a constant multiple of a heavy gate's merges with it; a repeated lighter partner (wall of rounds 836,
  847) must therefore have positions where the weight ratio changes. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDelIn
namespace LibAccPropMerge
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccFE1 (six_pos)

theorem sw_prop (a a' : Nat → Nat) (c : Nat) (y : Nat → Bool) :
    ∀ n, (∀ e, e < n → a' e = md 6 (c * a e)) → md 6 (sw a' y n) = md 6 (c * sw a y n)
  | 0, _ => by show md 6 0 = md 6 (c * 0); rw [Nat.mul_zero]
  | n + 1, hp => by
    have ih := sw_prop a a' c y n (fun e he => hp e (Nat.lt_succ_of_lt he))
    show md 6 (sw a' y n + cond (y n) (a' n) 0) = md 6 (c * (sw a y n + cond (y n) (a n) 0))
    rw [hp n (Nat.lt_succ_self n)]
    cases y n
    · show md 6 (sw a' y n + 0) = md 6 (c * (sw a y n + 0))
      rw [Nat.add_zero, Nat.add_zero, ih]
    · show md 6 (sw a' y n + md 6 (c * a n)) = md 6 (c * (sw a y n + a n))
      rw [LibMod.md_add six_pos, LibMod.md_md six_pos, ih, ← LibMod.md_add six_pos, Nat.mul_add]

theorem gate_prop (h : Nat → Bool) (a a' : Nat → Nat) (c n : Nat) (hp : ∀ e, e < n → a' e = md 6 (c * a e))
    (y : Nat → Bool) : h (md 6 (sw a' y n)) = (fun v => h (md 6 (c * v))) (md 6 (sw a y n)) := by
  show h (md 6 (sw a' y n)) = h (md 6 (c * md 6 (sw a y n)))
  rw [LibMod.md_mul_r six_pos, sw_prop a a' c y n hp]

/-- **merge_prop.** -/
theorem merge_prop (h h' : Nat → Bool) (a a' : Nat → Nat) (c n : Nat) (hp : ∀ e, e < n → a' e = md 6 (c * a e))
    (y : Nat → Bool) :
    xor (h (md 6 (sw a y n))) (h' (md 6 (sw a' y n))) =
      (fun v => xor (h v) (h' (md 6 (c * v)))) (md 6 (sw a y n)) := by
  show _ = xor (h (md 6 (sw a y n))) (h' (md 6 (c * md 6 (sw a y n))))
  rw [gate_prop h' a a' c n hp y]

end LibAccPropMerge

#print axioms LibAccPropMerge.sw_prop
#print axioms LibAccPropMerge.gate_prop
#print axioms LibAccPropMerge.merge_prop
