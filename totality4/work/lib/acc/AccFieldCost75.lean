/-
  lib/acc/AccFieldCost75.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F75: bit bounds of the
  gate parameters gAu' and gWu' (AccFieldCost36): with b = depth (2B + 1),
      gAu' K B T E ≤ 2^((b·K + 1)·T + (b·pp (K+1) E·K + 1)·E + 4)                              (gAu_bits)
  and X ≤ 2^a gives depth X ≤ a + 1 (depth_of_b), so the gate term bound a = gAu'·2^gWu' has bit length polynomial in
  K, E, T, W and depth B (a_bits).
    one_add_b, depth_of_b, gAu_bits, a_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost74

namespace LibAccFieldCost75
open LibAccFieldCost23 LibAccFieldCost42 LibAccFieldCost36 LibAccLucasB LibAccAmpDepth

theorem one_add_b {y a : Nat} (h : y ≤ 2 ^ a) : 1 + y ≤ 2 ^ (a + 1) :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 y)) (b_add h (pow2_mono (Nat.zero_le a)))

theorem depth_of_b {X a : Nat} (h : X ≤ 2 ^ a) : depth X ≤ a + 1 :=
  depth_le_of X (a + 1) (Nat.lt_of_le_of_lt h (by
    show 2 ^ a < 2 ^ a * 2
    rw [Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos a)))

theorem gAu_bits (K B T E : Nat) :
    gAu' K B T E ≤ 2 ^ ((depth (2 * B + 1) * K + 1) * T + (depth (2 * B + 1) * pp (K + 1) E * K + 1) * E + 4) := by
  unfold gAu'
  have hb := b_depth (2 * B + 1)
  have hb1 : B + 1 ≤ 2 ^ depth (2 * B + 1) :=
    Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left B B) (Nat.le_of_eq (by lib_nat)))) hb
  generalize depth (2 * B + 1) = b at hb hb1
  have t1 : (1 + (2 * B + 1) ^ K) ^ T ≤ 2 ^ ((b * K + 1) * T) := by
    rw [← LibAccFieldCost42.pow_mul2] ; exact LibAccFieldCost2.pow_base' (one_add_b (b_pow hb K)) T
  have t2 : 1 + (1 + (B + 1) ^ K) ^ T ≤ 2 ^ ((b * K + 1) * T + 1) := by
    refine one_add_b ?_
    rw [← LibAccFieldCost42.pow_mul2]; exact LibAccFieldCost2.pow_base' (one_add_b (b_pow hb1 K)) T
  have t3 : 1 + (1 + ((B + 1) ^ pp (K + 1) E) ^ K) ^ E ≤ 2 ^ ((b * pp (K + 1) E * K + 1) * E + 1) := by
    refine one_add_b ?_
    rw [← LibAccFieldCost42.pow_mul2]
    exact LibAccFieldCost2.pow_base' (one_add_b (b_pow (b_pow hb1 _) K)) E
  generalize hZ : (b * K + 1) * T + (b * pp (K + 1) E * K + 1) * E = Z
  have z1 : (b * K + 1) * T + 1 ≤ Z + 1 := by rw [← hZ]; exact Nat.succ_le_succ (Nat.le_add_right _ _)
  have z2 : (b * pp (K + 1) E * K + 1) * E + 1 ≤ Z + 1 := by rw [← hZ]; exact Nat.succ_le_succ (Nat.le_add_left _ _)
  have s1 := b_add (b_mono t1 (Nat.le_trans (Nat.le_succ _) z1)) (b_mono t2 z1)
  have s2 := b_add (b_mono s1 (Nat.le_refl _)) (b_mono t3 (Nat.le_trans z2 (Nat.le_succ _)))
  have s3 := b_add (b_mono s2 (Nat.le_refl _)) (b_mono (pow2_mono (Nat.zero_le (Z + 1 + 1 + 1)) : 1 ≤ _) (Nat.le_refl _))
  exact b_mono s3 (Nat.le_of_eq (by lib_nat))

theorem a_bits (K B T E : Nat) :
    depth (gAu' K B T E * 2 ^ gWu' K T E + 1) ≤
      (depth (2 * B + 1) * K + 1) * T + (depth (2 * B + 1) * pp (K + 1) E * K + 1) * E + 4 + gWu' K T E + 2 :=
  depth_of_b (b_add (b_mono (b_mul (gAu_bits K B T E) (Nat.le_refl _)) (Nat.le_refl _))
    (pow2_mono (Nat.zero_le _)))

end LibAccFieldCost75

#print axioms LibAccFieldCost75.one_add_b
#print axioms LibAccFieldCost75.depth_of_b
#print axioms LibAccFieldCost75.gAu_bits
#print axioms LibAccFieldCost75.a_bits
