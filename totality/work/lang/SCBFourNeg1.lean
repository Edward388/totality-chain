/-
  lang/SCBFourNeg1 — SC_MAP step S11-B6, Fourier route (g = 1). The Fourier correspondence F of lang/SCBFourExp1
  commutes with [−1]^*, which acts on the exterior model by (−1)^(degree): +1 on the digits 0, 3 (1, x ∧ y) and −1 on
  1, 2 (x, y). Entrywise, F_(a c) n_c = n_a F_(a c) for all digits a, c (neg_ac, 16 entries), since F only maps degree
  k to degree 2 − k, which has the same parity. With lang/SCBFourSq1 (F^2 = −1) this is the g = 1 case of the relation
  between F and [−1]^* on the B6 Fourier route; it does not close B6.
    neg_00, neg_01, neg_02, neg_03, neg_10, neg_11, neg_12, neg_13, neg_20, neg_21, neg_22, neg_23, neg_30, neg_31, neg_32, neg_33
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourNeg1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

theorem neg_00 : K.mul (corr K (expT K) 0 0) K.one = K.mul K.one (corr K (expT K) 0 0) := by
  rw [SCBFourExp1.four_00 K]
  lib_ring

theorem neg_01 : K.mul (corr K (expT K) 0 1) (K.neg K.one) = K.mul K.one (corr K (expT K) 0 1) := by
  rw [SCBFourExp1.four_01 K]
  lib_ring

theorem neg_02 : K.mul (corr K (expT K) 0 2) (K.neg K.one) = K.mul K.one (corr K (expT K) 0 2) := by
  rw [SCBFourExp1.four_02 K]
  lib_ring

theorem neg_03 : K.mul (corr K (expT K) 0 3) K.one = K.mul K.one (corr K (expT K) 0 3) := by
  rw [SCBFourExp1.four_03 K]
  lib_ring

theorem neg_10 : K.mul (corr K (expT K) 1 0) K.one = K.mul (K.neg K.one) (corr K (expT K) 1 0) := by
  rw [SCBFourExp1.four_10 K]
  lib_ring

theorem neg_11 : K.mul (corr K (expT K) 1 1) (K.neg K.one) = K.mul (K.neg K.one) (corr K (expT K) 1 1) := by
  rw [SCBFourExp1.four_11 K]
  lib_ring

theorem neg_12 : K.mul (corr K (expT K) 1 2) (K.neg K.one) = K.mul (K.neg K.one) (corr K (expT K) 1 2) := by
  rw [SCBFourExp1.four_12 K]
  lib_ring

theorem neg_13 : K.mul (corr K (expT K) 1 3) K.one = K.mul (K.neg K.one) (corr K (expT K) 1 3) := by
  rw [SCBFourExp1.four_13 K]
  lib_ring

theorem neg_20 : K.mul (corr K (expT K) 2 0) K.one = K.mul (K.neg K.one) (corr K (expT K) 2 0) := by
  rw [SCBFourExp1.four_20 K]
  lib_ring

theorem neg_21 : K.mul (corr K (expT K) 2 1) (K.neg K.one) = K.mul (K.neg K.one) (corr K (expT K) 2 1) := by
  rw [SCBFourExp1.four_21 K]

theorem neg_22 : K.mul (corr K (expT K) 2 2) (K.neg K.one) = K.mul (K.neg K.one) (corr K (expT K) 2 2) := by
  rw [SCBFourExp1.four_22 K]
  lib_ring

theorem neg_23 : K.mul (corr K (expT K) 2 3) K.one = K.mul (K.neg K.one) (corr K (expT K) 2 3) := by
  rw [SCBFourExp1.four_23 K]
  lib_ring

theorem neg_30 : K.mul (corr K (expT K) 3 0) K.one = K.mul K.one (corr K (expT K) 3 0) := by
  rw [SCBFourExp1.four_30 K]

theorem neg_31 : K.mul (corr K (expT K) 3 1) (K.neg K.one) = K.mul K.one (corr K (expT K) 3 1) := by
  rw [SCBFourExp1.four_31 K]
  lib_ring

theorem neg_32 : K.mul (corr K (expT K) 3 2) (K.neg K.one) = K.mul K.one (corr K (expT K) 3 2) := by
  rw [SCBFourExp1.four_32 K]
  lib_ring

theorem neg_33 : K.mul (corr K (expT K) 3 3) K.one = K.mul K.one (corr K (expT K) 3 3) := by
  rw [SCBFourExp1.four_33 K]
  lib_ring

end

end SCBFourNeg1

#print axioms SCBFourNeg1.neg_00
#print axioms SCBFourNeg1.neg_01
#print axioms SCBFourNeg1.neg_02
#print axioms SCBFourNeg1.neg_03
#print axioms SCBFourNeg1.neg_10
#print axioms SCBFourNeg1.neg_11
#print axioms SCBFourNeg1.neg_12
#print axioms SCBFourNeg1.neg_13
#print axioms SCBFourNeg1.neg_20
#print axioms SCBFourNeg1.neg_21
#print axioms SCBFourNeg1.neg_22
#print axioms SCBFourNeg1.neg_23
#print axioms SCBFourNeg1.neg_30
#print axioms SCBFourNeg1.neg_31
#print axioms SCBFourNeg1.neg_32
#print axioms SCBFourNeg1.neg_33
