/-
  lib/acc/AccFieldCost23.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F23: the bit length
  bound Z used by the charged counts F19, F21, F22. The bit search depth B of AccAmpDepth never passes the first Z with
  B < 2^Z:
      B < 2^Z → depth B ≤ Z                                                                   (depth_le_of)
  and in general depth B ≤ 2·B (depth_le_twice). So every Z-condition (msOK, bdOK, tFCost_le) holds as soon as all the
  numbers met are below 2^Z, where Z is the bit length of the largest of them; and Z is at most twice that number.
    pow2_mono, depthAux_le_of, depth_le_of, depth_le_twice
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost22

namespace LibAccFieldCost23
open LibAccAmpDepth

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    subst hc
    induction c with
    | zero => exact Nat.le_refl _
    | succ c ih =>
      exact Nat.le_trans (ih (Nat.le_add_right a c))
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_two)) (Nat.le_of_eq (Nat.pow_succ 2 (a + c)).symm))

theorem depthAux_le_of (B Z : Nat) (hB : B < 2 ^ Z) : ∀ f j, j ≤ Z → depthAux B f j ≤ Z
  | 0, j, hj => hj
  | f + 1, j, hj => by
    show (match Nat.ble (B + 1) (2 ^ j) with
      | true => j
      | false => depthAux B f (j + 1)) ≤ Z
    cases hb : Nat.ble (B + 1) (2 ^ j) with
    | true => exact hj
    | false =>
      show depthAux B f (j + 1) ≤ Z
      refine depthAux_le_of B Z hB f (j + 1) ?_
      cases Nat.lt_or_ge j Z with
      | inl h => exact h
      | inr h =>
        have h1 : B + 1 ≤ 2 ^ j := Nat.le_trans hB (pow2_mono h)
        have h2 := Nat.ble_eq_true_of_le h1
        rw [hb] at h2
        exact Bool.noConfusion h2

/-- **The bit search stops at the bit length.** -/
theorem depth_le_of (B Z : Nat) (hB : B < 2 ^ Z) : depth B ≤ Z :=
  depthAux_le_of B Z hB B 0 (Nat.zero_le Z)

/-- **A crude bound.** -/
theorem depth_le_twice (B : Nat) : depth B ≤ 2 * B :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (lt_pow2 (depth B)) (depth_le B))

end LibAccFieldCost23

#print axioms LibAccFieldCost23.pow2_mono
#print axioms LibAccFieldCost23.depthAux_le_of
#print axioms LibAccFieldCost23.depth_le_of
#print axioms LibAccFieldCost23.depth_le_twice
