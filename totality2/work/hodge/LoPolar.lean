/-
  hodge/LoPolar.lean — HODGE goal HC-T1c-f2c (v) (lower/lower injectivity, polar form): a nonzero
  q = (q1, q2) with S = |q1| + |q2| is q = S · v with v = q / S and |v1| + |v2| = 1, the form hodge/LoInj needs.
    abs_of_nn    |y| = y for y >= 0
    abs_of_np    |y| = −y for y <= 0
    abs_scale    |c x| = c |x| for c >= 0
    inv_nn       1/S >= 0 for S >= 0, S ≠ 0
    polar        v_i = q_i / S: |v1| + |v2| = 1 and q_i = S v_i
  Lean 4 core plus hodge/LoClamp, lib/RatField. Proofs by hand.
-/
import hodge.LoClamp
import lib.RatField

namespace LoPolar
open LibRat Open.RQ QAbs LoClamp LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem abs_of_nn (y : Q) (h : ratPos.nn y) : absQ y = y := by
  cases abs_cases y with
  | inl p => exact p.1
  | inr p =>
    have z := rat_antisymm y h p.2
    rw [z]
    all_goals rfl

theorem abs_of_np (y : Q) (h : ratPos.nn (N y)) : absQ y = N y := by
  cases abs_cases y with
  | inr p => exact p.1
  | inl p =>
    have z := rat_antisymm y p.2 h
    rw [z]
    all_goals rfl

theorem abs_scale (c x : Q) (hc : ratPos.nn c) : absQ (M c x) = M c (absQ x) := by
  cases abs_cases x with
  | inl p =>
    rw [p.1, abs_of_nn (M c x) (ratPos.nn_mul _ _ hc p.2)]
  | inr p =>
    rw [p.1, abs_of_np (M c x) (nn_eq _ (M c (N x)) (by lib_ring) (ratPos.nn_mul _ _ hc p.2))]
    lib_ring

theorem inv_one (S : Q) (hz : S ≠ zeroQ) : M S (invQ S) = ratR.one := mul_invQ S hz

theorem inv_nn (S : Q) (hS : ratPos.nn S) (hz : S ≠ zeroQ) : ratPos.nn (invQ S) := by
  have e := inv_one S hz
  have h1 : ratPos.nn (M S (invQ S)) := by
    rw [e]
    exact ⟨1, rfl⟩
  exact cancel_pos S (invQ S) hS hz h1

theorem scale_back (S q : Q) (hz : S ≠ zeroQ) : M S (M (invQ S) q) = q := by
  have e1 : M S (M (invQ S) q) = M (M S (invQ S)) q := by lib_ring
  rw [e1, inv_one S hz]
  lib_ring

/-- **Polar form**: q = S v with |v|₁ = 1, S = |q|₁ ≠ 0. -/
theorem polar (q1 q2 : Q) (hz : A (absQ q1) (absQ q2) ≠ zeroQ) :
    A (absQ (M (invQ (A (absQ q1) (absQ q2))) q1)) (absQ (M (invQ (A (absQ q1) (absQ q2))) q2)) = ratR.one ∧
    M (A (absQ q1) (absQ q2)) (M (invQ (A (absQ q1) (absQ q2))) q1) = q1 ∧
    M (A (absQ q1) (absQ q2)) (M (invQ (A (absQ q1) (absQ q2))) q2) = q2 := by
  have hS : ratPos.nn (A (absQ q1) (absQ q2)) := ratPos.nn_add _ _ (abs_nn q1) (abs_nn q2)
  have hi := inv_nn _ hS hz
  refine ⟨?_, scale_back _ q1 hz, scale_back _ q2 hz⟩
  rw [abs_scale _ q1 hi, abs_scale _ q2 hi]
  have e : A (M (invQ (A (absQ q1) (absQ q2))) (absQ q1)) (M (invQ (A (absQ q1) (absQ q2))) (absQ q2))
      = M (A (absQ q1) (absQ q2)) (invQ (A (absQ q1) (absQ q2))) := by lib_ring
  rw [e]
  exact inv_one _ hz

end LoPolar

#print axioms LoPolar.nn_eq
#print axioms LoPolar.abs_of_nn
#print axioms LoPolar.abs_of_np
#print axioms LoPolar.abs_scale
#print axioms LoPolar.inv_one
#print axioms LoPolar.inv_nn
#print axioms LoPolar.scale_back
#print axioms LoPolar.polar
