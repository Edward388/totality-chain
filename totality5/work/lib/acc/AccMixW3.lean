/-
  lib/acc/AccMixW3.lean — T46 shared library, P vs NP cell 5' (round 796). **The MOD_3 part of a MOD_6 gate.** A
  function f with f v + f (v+1) + f (v+2) = 0 for all v (the kernel of 1 + T + T^2) has period 3 (per3) and its
  difference is a shift: Dw 1 f v = f (v + 2) (D1_shift), hence Dpow 1 N f v = f (v + 2 N) (pow_shift). So a gate whose
  function lies in this part has coefficient f (o + 2 N) on a set with type data (N, o): it reads only the weighted sum
  mod 3. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixCluster
namespace LibAccMixW3
set_option autoImplicit false
open LibAccMixDiff (Dw Dpow Dpow_congr)

def K3 (f : Nat → Bool) : Prop := ∀ v, xor (xor (f v) (f (v + 1))) (f (v + 2)) = false

theorem D1_shift (f : Nat → Bool) (h : K3 f) (v : Nat) : Dw 1 f v = f (v + 2) := by
  have a := h v
  show xor (f v) (f (v + 1)) = f (v + 2)
  revert a; cases f v <;> cases f (v + 1) <;> cases f (v + 2) <;> intro a <;> first | rfl | exact absurd a (by decide)

theorem per3 (f : Nat → Bool) (h : K3 f) (v : Nat) : f (v + 3) = f v := by
  have a := h v
  have b := h (v + 1)
  have e1 : v + 1 + 1 = v + 2 := rfl
  have e2 : v + 1 + 2 = v + 3 := rfl
  rw [e1, e2] at b
  revert a b; cases f v <;> cases f (v + 1) <;> cases f (v + 2) <;> cases f (v + 3) <;> intro a b <;>
    first | rfl | exact absurd a (by decide) | exact absurd b (by decide)

theorem K3_shift (f : Nat → Bool) (h : K3 f) (c : Nat) : K3 (fun u => f (u + c)) := fun v => by
  show xor (xor (f (v + c)) (f (v + 1 + c))) (f (v + 2 + c)) = false
  have e1 : v + 1 + c = v + c + 1 := by rw [Nat.add_right_comm]
  have e2 : v + 2 + c = v + c + 2 := by rw [Nat.add_right_comm]
  rw [e1, e2]; exact h (v + c)

theorem K3_D1 (f : Nat → Bool) (h : K3 f) : K3 (Dw 1 f) := fun v => by
  rw [D1_shift f h v, D1_shift f h (v + 1), D1_shift f h (v + 2)]
  have e1 : v + 1 + 2 = v + 2 + 1 := rfl
  have e2 : v + 2 + 2 = v + 2 + 2 := rfl
  rw [e1]; exact h (v + 2)

/-- **On the MOD_3 part, N differences are a shift by 2N.** -/
theorem pow_shift (f : Nat → Bool) (h : K3 f) : ∀ N v, Dpow 1 N f v = f (v + 2 * N)
  | 0, v => rfl
  | N + 1, v => by
    show Dw 1 (Dpow 1 N f) v = f (v + 2 * (N + 1))
    show xor (Dpow 1 N f v) (Dpow 1 N f (v + 1)) = f (v + 2 * (N + 1))
    rw [pow_shift f h N v, pow_shift f h N (v + 1)]
    have e : v + 1 + 2 * N = v + 2 * N + 1 := by rw [Nat.add_right_comm]
    rw [e]
    have d := D1_shift (fun u => f (u + 2 * N)) (K3_shift f h (2 * N)) v
    have e3 : v + 2 * (N + 1) = v + 2 + 2 * N := by rw [Nat.mul_succ, Nat.add_comm (2 * N) 2, ← Nat.add_assoc]
    have d' : xor (f (v + 2 * N)) (f (v + 1 + 2 * N)) = f (v + 2 + 2 * N) := d
    rw [e] at d'
    rw [e3]; exact d'

end LibAccMixW3

#print axioms LibAccMixW3.K3
#print axioms LibAccMixW3.D1_shift
#print axioms LibAccMixW3.per3
#print axioms LibAccMixW3.K3_shift
#print axioms LibAccMixW3.K3_D1
#print axioms LibAccMixW3.pow_shift
