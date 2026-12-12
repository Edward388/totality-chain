/-
  lang/H2Bnd11c — T51 / G4 (b2), (E1b uniform) row 2: box bound 3 of 4 for h2 = Hi(2, θ, 2) on O² (split from
  lang/H2Bound11, one certificate per module; data/t51/h2bound_gen.py).
  Lean 4 core only, proofs by hand (lib_int, GaussEuclid.nas), no axioms.
-/
import lang.H2Bnd11a

namespace H2Bound11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_3 (v1 v2 v3 v4 : Int) (m : Nat) (h : IdealCnt11b.h2 ((v1, v2), (v3, v4)) = Int.ofNat m) :
    Int.natAbs v3 ≤ 120 * m := by
  have h' : 2 * (v1 * v1 + v1 * v2 + 3 * (v2 * v2)) + (2 * ((v1 + v2) * (0 * v3 - 3 * (1 * v4)) - 3 * ((-v2) * (0 * v4 + 1 * v3 + 1 * v4))) + ((v1 + v2) * (0 * v4 + 1 * v3 + 1 * v4) + (-v2) * (0 * v3 - 3 * (1 * v4)) + (-v2) * (0 * v4 + 1 * v3 + 1 * v4))) + 2 * (v3 * v3 + v3 * v4 + 3 * (v4 * v4)) = Int.ofNat m := (h2_poly v1 v2 v3 v4).symm.trans h
  have hN : 3 * (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (-5) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (-5) * v4)) + 33 * (Int.natAbs ((2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((2) * v2 + (1) * v3 + (1) * v4)) + 1 * (Int.natAbs ((1) * v3 + (6) * v4) * Int.natAbs ((1) * v3 + (6) * v4)) + 11 * (Int.natAbs (v3) * Int.natAbs (v3)) = 24 * m := Int.ofNat.inj (by
    show 3 * Int.ofNat (Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (-5) * v4) * Int.natAbs ((4) * v1 + (2) * v2 + (1) * v3 + (-5) * v4)) + 33 * Int.ofNat (Int.natAbs ((2) * v2 + (1) * v3 + (1) * v4) * Int.natAbs ((2) * v2 + (1) * v3 + (1) * v4)) + 1 * Int.ofNat (Int.natAbs ((1) * v3 + (6) * v4) * Int.natAbs ((1) * v3 + (6) * v4)) + 11 * Int.ofNat (Int.natAbs (v3) * Int.natAbs (v3)) = 24 * Int.ofNat m
    rw [GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, GaussEuclid.nas, ← h']
    lib_int)
  have s1 : Int.natAbs v3 ≤ 11 * (Int.natAbs v3 * Int.natAbs v3) :=
    Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 1 10)))
  have s2 : 11 * (Int.natAbs v3 * Int.natAbs v3) ≤ 24 * m :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hN)
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.mul_le_mul_right m (Nat.le_add_left 24 96)))


end H2Bound11

#print axioms H2Bound11.bound_3
