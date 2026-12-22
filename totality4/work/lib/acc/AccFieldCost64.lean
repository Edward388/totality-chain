/-
  lib/acc/AccFieldCost64.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F64: the level factor
  3^J of the closed cost forms is polynomial in the bit bound of the norm: if depth N ≤ Q then
      3^(depth2 N) ≤ (2·(depth 2 + Q) + 1)^2                                                     (three_J)
  (three_depth2, AccDepth2, with depth (2N) ≤ depth 2 + depth N). With nn_le (AccFieldCost39), Q = A^Km, so the
  factors 3^J·W of ux_bits (AccFieldCost43) and the bit bounds γ, w of sat_save_bits (AccFieldCost63) are polynomial
  in A^Km.
    three_J, three_J_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost63

namespace LibAccFieldCost64
open LibAccDepth2 LibAccAmpDepth

theorem three_J (N Q : Nat) (h : depth N ≤ Q) :
    3 ^ depth2 N ≤ (2 * (depth 2 + Q) + 1) * (2 * (depth 2 + Q) + 1) := by
  have h1 : depth (2 * N) ≤ depth 2 + Q :=
    Nat.le_trans (LibAccClosedBound.depth_mul 2 N) (Nat.add_le_add_left h _)
  have h2 : 2 * depth (2 * N) + 1 ≤ 2 * (depth 2 + Q) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 h1)
  exact Nat.le_trans (three_depth2 N) (Nat.mul_le_mul h2 h2)

theorem three_J_mul (N Q W : Nat) (h : depth N ≤ Q) :
    3 ^ depth2 N * W ≤ (2 * (depth 2 + Q) + 1) * (2 * (depth 2 + Q) + 1) * W :=
  Nat.mul_le_mul_right W (three_J N Q h)

end LibAccFieldCost64

#print axioms LibAccFieldCost64.three_J
#print axioms LibAccFieldCost64.three_J_mul
