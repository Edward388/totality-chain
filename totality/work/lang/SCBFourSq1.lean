/-
  lang/SCBFourSq1 — SC_MAP step S11-B6, Fourier route (g = 1). The Fourier correspondence F of lang/SCBFourExp1
  (1 ↦ −x' ∧ y', x ↦ y', y ↦ −x', x ∧ y ↦ 1, with the polarisation identification) squares to minus the identity:
      Σ_b F_(a b) F_(b c) = −δ_(a c)   for all digits a, c ∈ {0, 1, 2, 3}                           (sq_ac, 16 entries)
  so F is invertible with F^(−1) = −F, and the inverse of the Fourier correspondence is algebraic as soon as F is
  (the form used on the B6 Fourier route; it does not close B6, which needs the algebraicity of F itself).
    sq_00, sq_01, sq_02, sq_03, sq_10, sq_11, sq_12, sq_13, sq_20, sq_21, sq_22, sq_23, sq_30, sq_31, sq_32, sq_33
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourSq1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

theorem sq_00 : (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) (corr K (expT K) 0 0)) (K.mul (corr K (expT K) 0 1) (corr K (expT K) 1 0))) (K.mul (corr K (expT K) 0 2) (corr K (expT K) 2 0))) (K.mul (corr K (expT K) 0 3) (corr K (expT K) 3 0))) = K.neg K.one := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_01 K, SCBFourExp1.four_10 K, SCBFourExp1.four_02 K, SCBFourExp1.four_20 K, SCBFourExp1.four_03 K, SCBFourExp1.four_30 K]
  lib_ring

theorem sq_01 : (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) (corr K (expT K) 0 1)) (K.mul (corr K (expT K) 0 1) (corr K (expT K) 1 1))) (K.mul (corr K (expT K) 0 2) (corr K (expT K) 2 1))) (K.mul (corr K (expT K) 0 3) (corr K (expT K) 3 1))) = K.zero := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_01 K, SCBFourExp1.four_11 K, SCBFourExp1.four_02 K, SCBFourExp1.four_21 K, SCBFourExp1.four_03 K, SCBFourExp1.four_31 K]
  lib_ring

theorem sq_02 : (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) (corr K (expT K) 0 2)) (K.mul (corr K (expT K) 0 1) (corr K (expT K) 1 2))) (K.mul (corr K (expT K) 0 2) (corr K (expT K) 2 2))) (K.mul (corr K (expT K) 0 3) (corr K (expT K) 3 2))) = K.zero := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_02 K, SCBFourExp1.four_01 K, SCBFourExp1.four_12 K, SCBFourExp1.four_22 K, SCBFourExp1.four_03 K, SCBFourExp1.four_32 K]
  lib_ring

theorem sq_03 : (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) (corr K (expT K) 0 3)) (K.mul (corr K (expT K) 0 1) (corr K (expT K) 1 3))) (K.mul (corr K (expT K) 0 2) (corr K (expT K) 2 3))) (K.mul (corr K (expT K) 0 3) (corr K (expT K) 3 3))) = K.zero := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_03 K, SCBFourExp1.four_01 K, SCBFourExp1.four_13 K, SCBFourExp1.four_02 K, SCBFourExp1.four_23 K, SCBFourExp1.four_33 K]
  lib_ring

theorem sq_10 : (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) (corr K (expT K) 0 0)) (K.mul (corr K (expT K) 1 1) (corr K (expT K) 1 0))) (K.mul (corr K (expT K) 1 2) (corr K (expT K) 2 0))) (K.mul (corr K (expT K) 1 3) (corr K (expT K) 3 0))) = K.zero := by
  rw [SCBFourExp1.four_10 K, SCBFourExp1.four_00 K, SCBFourExp1.four_11 K, SCBFourExp1.four_12 K, SCBFourExp1.four_20 K, SCBFourExp1.four_13 K, SCBFourExp1.four_30 K]
  lib_ring

theorem sq_11 : (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) (corr K (expT K) 0 1)) (K.mul (corr K (expT K) 1 1) (corr K (expT K) 1 1))) (K.mul (corr K (expT K) 1 2) (corr K (expT K) 2 1))) (K.mul (corr K (expT K) 1 3) (corr K (expT K) 3 1))) = K.neg K.one := by
  rw [SCBFourExp1.four_10 K, SCBFourExp1.four_01 K, SCBFourExp1.four_11 K, SCBFourExp1.four_12 K, SCBFourExp1.four_21 K, SCBFourExp1.four_13 K, SCBFourExp1.four_31 K]
  lib_ring

theorem sq_12 : (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) (corr K (expT K) 0 2)) (K.mul (corr K (expT K) 1 1) (corr K (expT K) 1 2))) (K.mul (corr K (expT K) 1 2) (corr K (expT K) 2 2))) (K.mul (corr K (expT K) 1 3) (corr K (expT K) 3 2))) = K.zero := by
  rw [SCBFourExp1.four_10 K, SCBFourExp1.four_02 K, SCBFourExp1.four_11 K, SCBFourExp1.four_12 K, SCBFourExp1.four_22 K, SCBFourExp1.four_13 K, SCBFourExp1.four_32 K]
  lib_ring

theorem sq_13 : (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) (corr K (expT K) 0 3)) (K.mul (corr K (expT K) 1 1) (corr K (expT K) 1 3))) (K.mul (corr K (expT K) 1 2) (corr K (expT K) 2 3))) (K.mul (corr K (expT K) 1 3) (corr K (expT K) 3 3))) = K.zero := by
  rw [SCBFourExp1.four_10 K, SCBFourExp1.four_03 K, SCBFourExp1.four_11 K, SCBFourExp1.four_13 K, SCBFourExp1.four_12 K, SCBFourExp1.four_23 K, SCBFourExp1.four_33 K]
  lib_ring

theorem sq_20 : (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) (corr K (expT K) 0 0)) (K.mul (corr K (expT K) 2 1) (corr K (expT K) 1 0))) (K.mul (corr K (expT K) 2 2) (corr K (expT K) 2 0))) (K.mul (corr K (expT K) 2 3) (corr K (expT K) 3 0))) = K.zero := by
  rw [SCBFourExp1.four_20 K, SCBFourExp1.four_00 K, SCBFourExp1.four_21 K, SCBFourExp1.four_10 K, SCBFourExp1.four_22 K, SCBFourExp1.four_23 K, SCBFourExp1.four_30 K]
  lib_ring

theorem sq_21 : (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) (corr K (expT K) 0 1)) (K.mul (corr K (expT K) 2 1) (corr K (expT K) 1 1))) (K.mul (corr K (expT K) 2 2) (corr K (expT K) 2 1))) (K.mul (corr K (expT K) 2 3) (corr K (expT K) 3 1))) = K.zero := by
  rw [SCBFourExp1.four_20 K, SCBFourExp1.four_01 K, SCBFourExp1.four_21 K, SCBFourExp1.four_11 K, SCBFourExp1.four_22 K, SCBFourExp1.four_23 K, SCBFourExp1.four_31 K]
  lib_ring

theorem sq_22 : (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) (corr K (expT K) 0 2)) (K.mul (corr K (expT K) 2 1) (corr K (expT K) 1 2))) (K.mul (corr K (expT K) 2 2) (corr K (expT K) 2 2))) (K.mul (corr K (expT K) 2 3) (corr K (expT K) 3 2))) = K.neg K.one := by
  rw [SCBFourExp1.four_20 K, SCBFourExp1.four_02 K, SCBFourExp1.four_21 K, SCBFourExp1.four_12 K, SCBFourExp1.four_22 K, SCBFourExp1.four_23 K, SCBFourExp1.four_32 K]
  lib_ring

theorem sq_23 : (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) (corr K (expT K) 0 3)) (K.mul (corr K (expT K) 2 1) (corr K (expT K) 1 3))) (K.mul (corr K (expT K) 2 2) (corr K (expT K) 2 3))) (K.mul (corr K (expT K) 2 3) (corr K (expT K) 3 3))) = K.zero := by
  rw [SCBFourExp1.four_20 K, SCBFourExp1.four_03 K, SCBFourExp1.four_21 K, SCBFourExp1.four_13 K, SCBFourExp1.four_22 K, SCBFourExp1.four_23 K, SCBFourExp1.four_33 K]
  lib_ring

theorem sq_30 : (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) (corr K (expT K) 0 0)) (K.mul (corr K (expT K) 3 1) (corr K (expT K) 1 0))) (K.mul (corr K (expT K) 3 2) (corr K (expT K) 2 0))) (K.mul (corr K (expT K) 3 3) (corr K (expT K) 3 0))) = K.zero := by
  rw [SCBFourExp1.four_30 K, SCBFourExp1.four_00 K, SCBFourExp1.four_31 K, SCBFourExp1.four_10 K, SCBFourExp1.four_32 K, SCBFourExp1.four_20 K, SCBFourExp1.four_33 K]
  lib_ring

theorem sq_31 : (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) (corr K (expT K) 0 1)) (K.mul (corr K (expT K) 3 1) (corr K (expT K) 1 1))) (K.mul (corr K (expT K) 3 2) (corr K (expT K) 2 1))) (K.mul (corr K (expT K) 3 3) (corr K (expT K) 3 1))) = K.zero := by
  rw [SCBFourExp1.four_30 K, SCBFourExp1.four_01 K, SCBFourExp1.four_31 K, SCBFourExp1.four_11 K, SCBFourExp1.four_32 K, SCBFourExp1.four_21 K, SCBFourExp1.four_33 K]
  lib_ring

theorem sq_32 : (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) (corr K (expT K) 0 2)) (K.mul (corr K (expT K) 3 1) (corr K (expT K) 1 2))) (K.mul (corr K (expT K) 3 2) (corr K (expT K) 2 2))) (K.mul (corr K (expT K) 3 3) (corr K (expT K) 3 2))) = K.zero := by
  rw [SCBFourExp1.four_30 K, SCBFourExp1.four_02 K, SCBFourExp1.four_31 K, SCBFourExp1.four_12 K, SCBFourExp1.four_32 K, SCBFourExp1.four_22 K, SCBFourExp1.four_33 K]
  lib_ring

theorem sq_33 : (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) (corr K (expT K) 0 3)) (K.mul (corr K (expT K) 3 1) (corr K (expT K) 1 3))) (K.mul (corr K (expT K) 3 2) (corr K (expT K) 2 3))) (K.mul (corr K (expT K) 3 3) (corr K (expT K) 3 3))) = K.neg K.one := by
  rw [SCBFourExp1.four_30 K, SCBFourExp1.four_03 K, SCBFourExp1.four_31 K, SCBFourExp1.four_13 K, SCBFourExp1.four_32 K, SCBFourExp1.four_23 K, SCBFourExp1.four_33 K]
  lib_ring

end

end SCBFourSq1

#print axioms SCBFourSq1.sq_00
#print axioms SCBFourSq1.sq_01
#print axioms SCBFourSq1.sq_02
#print axioms SCBFourSq1.sq_03
#print axioms SCBFourSq1.sq_10
#print axioms SCBFourSq1.sq_11
#print axioms SCBFourSq1.sq_12
#print axioms SCBFourSq1.sq_13
#print axioms SCBFourSq1.sq_20
#print axioms SCBFourSq1.sq_21
#print axioms SCBFourSq1.sq_22
#print axioms SCBFourSq1.sq_23
#print axioms SCBFourSq1.sq_30
#print axioms SCBFourSq1.sq_31
#print axioms SCBFourSq1.sq_32
#print axioms SCBFourSq1.sq_33
