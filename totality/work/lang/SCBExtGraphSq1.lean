/-
  lang/SCBExtGraphSq1 — SC_MAP step S4h on the exterior model (g = 1): composing the graph of [−1] with itself gives
  the diagonal. With the action matrices of lang/SCBExtGraphNeg1 (corr [Γ_(−1)]) and lang/SCBExtDiag1 (corr [Δ]),
      Σ_b corr[Γ_(−1)]_(a b) corr[Γ_(−1)]_(b c) = corr[Δ]_(a c)                                    (sq_ac, 16 entries)
  i.e. [−1] ∘ [−1] = id at the level of the actions of algebraic correspondences (exterior model only; S4 stays
  open).
    sq_00, sq_01, sq_02, sq_03, sq_10, sq_11, sq_12, sq_13, sq_20, sq_21, sq_22, sq_23, sq_30, sq_31, sq_32, sq_33
  Lean 4 core plus lang/SCBExtGraphNeg1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtGraphNeg1

namespace SCBExtGraphSq1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

theorem sq_00 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 0) (corr K (SCBExtGraphNeg1.gN K) 0 0)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 1) (corr K (SCBExtGraphNeg1.gN K) 1 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 2) (corr K (SCBExtGraphNeg1.gN K) 2 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 3) (corr K (SCBExtGraphNeg1.gN K) 3 0))
    = corr K (SCBExtDiag1.dT K) 0 0 := by
  rw [SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_30 K, SCBExtDiag1.diag_00 K]
  lib_ring

theorem sq_01 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 0) (corr K (SCBExtGraphNeg1.gN K) 0 1)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 1) (corr K (SCBExtGraphNeg1.gN K) 1 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 2) (corr K (SCBExtGraphNeg1.gN K) 2 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 3) (corr K (SCBExtGraphNeg1.gN K) 3 1))
    = corr K (SCBExtDiag1.dT K) 0 1 := by
  rw [SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_31 K, SCBExtDiag1.diag_01 K]
  lib_ring

theorem sq_02 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 0) (corr K (SCBExtGraphNeg1.gN K) 0 2)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 1) (corr K (SCBExtGraphNeg1.gN K) 1 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 2) (corr K (SCBExtGraphNeg1.gN K) 2 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 3) (corr K (SCBExtGraphNeg1.gN K) 3 2))
    = corr K (SCBExtDiag1.dT K) 0 2 := by
  rw [SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_32 K, SCBExtDiag1.diag_02 K]
  lib_ring

theorem sq_03 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 0) (corr K (SCBExtGraphNeg1.gN K) 0 3)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 1) (corr K (SCBExtGraphNeg1.gN K) 1 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 2) (corr K (SCBExtGraphNeg1.gN K) 2 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 0 3) (corr K (SCBExtGraphNeg1.gN K) 3 3))
    = corr K (SCBExtDiag1.dT K) 0 3 := by
  rw [SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_03 K]
  lib_ring

theorem sq_10 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 0) (corr K (SCBExtGraphNeg1.gN K) 0 0)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 1) (corr K (SCBExtGraphNeg1.gN K) 1 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 2) (corr K (SCBExtGraphNeg1.gN K) 2 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 3) (corr K (SCBExtGraphNeg1.gN K) 3 0))
    = corr K (SCBExtDiag1.dT K) 1 0 := by
  rw [SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_30 K, SCBExtDiag1.diag_10 K]
  lib_ring

theorem sq_11 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 0) (corr K (SCBExtGraphNeg1.gN K) 0 1)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 1) (corr K (SCBExtGraphNeg1.gN K) 1 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 2) (corr K (SCBExtGraphNeg1.gN K) 2 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 3) (corr K (SCBExtGraphNeg1.gN K) 3 1))
    = corr K (SCBExtDiag1.dT K) 1 1 := by
  rw [SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_31 K, SCBExtDiag1.diag_11 K]
  lib_ring

theorem sq_12 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 0) (corr K (SCBExtGraphNeg1.gN K) 0 2)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 1) (corr K (SCBExtGraphNeg1.gN K) 1 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 2) (corr K (SCBExtGraphNeg1.gN K) 2 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 3) (corr K (SCBExtGraphNeg1.gN K) 3 2))
    = corr K (SCBExtDiag1.dT K) 1 2 := by
  rw [SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_32 K, SCBExtDiag1.diag_12 K]
  lib_ring

theorem sq_13 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 0) (corr K (SCBExtGraphNeg1.gN K) 0 3)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 1) (corr K (SCBExtGraphNeg1.gN K) 1 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 2) (corr K (SCBExtGraphNeg1.gN K) 2 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 1 3) (corr K (SCBExtGraphNeg1.gN K) 3 3))
    = corr K (SCBExtDiag1.dT K) 1 3 := by
  rw [SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_13 K]
  lib_ring

theorem sq_20 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 0) (corr K (SCBExtGraphNeg1.gN K) 0 0)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 1) (corr K (SCBExtGraphNeg1.gN K) 1 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 2) (corr K (SCBExtGraphNeg1.gN K) 2 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 3) (corr K (SCBExtGraphNeg1.gN K) 3 0))
    = corr K (SCBExtDiag1.dT K) 2 0 := by
  rw [SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_30 K, SCBExtDiag1.diag_20 K]
  lib_ring

theorem sq_21 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 0) (corr K (SCBExtGraphNeg1.gN K) 0 1)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 1) (corr K (SCBExtGraphNeg1.gN K) 1 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 2) (corr K (SCBExtGraphNeg1.gN K) 2 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 3) (corr K (SCBExtGraphNeg1.gN K) 3 1))
    = corr K (SCBExtDiag1.dT K) 2 1 := by
  rw [SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_31 K, SCBExtDiag1.diag_21 K]
  lib_ring

theorem sq_22 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 0) (corr K (SCBExtGraphNeg1.gN K) 0 2)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 1) (corr K (SCBExtGraphNeg1.gN K) 1 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 2) (corr K (SCBExtGraphNeg1.gN K) 2 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 3) (corr K (SCBExtGraphNeg1.gN K) 3 2))
    = corr K (SCBExtDiag1.dT K) 2 2 := by
  rw [SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_32 K, SCBExtDiag1.diag_22 K]
  lib_ring

theorem sq_23 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 0) (corr K (SCBExtGraphNeg1.gN K) 0 3)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 1) (corr K (SCBExtGraphNeg1.gN K) 1 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 2) (corr K (SCBExtGraphNeg1.gN K) 2 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 2 3) (corr K (SCBExtGraphNeg1.gN K) 3 3))
    = corr K (SCBExtDiag1.dT K) 2 3 := by
  rw [SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_23 K]
  lib_ring

theorem sq_30 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 0) (corr K (SCBExtGraphNeg1.gN K) 0 0)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 1) (corr K (SCBExtGraphNeg1.gN K) 1 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 2) (corr K (SCBExtGraphNeg1.gN K) 2 0))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 3) (corr K (SCBExtGraphNeg1.gN K) 3 0))
    = corr K (SCBExtDiag1.dT K) 3 0 := by
  rw [SCBExtGraphNeg1.gneg_30 K, SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_31 K, SCBExtGraphNeg1.gneg_10 K, SCBExtGraphNeg1.gneg_32 K, SCBExtGraphNeg1.gneg_20 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_30 K]
  lib_ring

theorem sq_31 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 0) (corr K (SCBExtGraphNeg1.gN K) 0 1)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 1) (corr K (SCBExtGraphNeg1.gN K) 1 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 2) (corr K (SCBExtGraphNeg1.gN K) 2 1))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 3) (corr K (SCBExtGraphNeg1.gN K) 3 1))
    = corr K (SCBExtDiag1.dT K) 3 1 := by
  rw [SCBExtGraphNeg1.gneg_30 K, SCBExtGraphNeg1.gneg_01 K, SCBExtGraphNeg1.gneg_31 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_32 K, SCBExtGraphNeg1.gneg_21 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_31 K]
  lib_ring

theorem sq_32 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 0) (corr K (SCBExtGraphNeg1.gN K) 0 2)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 1) (corr K (SCBExtGraphNeg1.gN K) 1 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 2) (corr K (SCBExtGraphNeg1.gN K) 2 2))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 3) (corr K (SCBExtGraphNeg1.gN K) 3 2))
    = corr K (SCBExtDiag1.dT K) 3 2 := by
  rw [SCBExtGraphNeg1.gneg_30 K, SCBExtGraphNeg1.gneg_02 K, SCBExtGraphNeg1.gneg_31 K, SCBExtGraphNeg1.gneg_12 K, SCBExtGraphNeg1.gneg_32 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_32 K]
  lib_ring

theorem sq_33 : K.add (K.add (K.add (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 0) (corr K (SCBExtGraphNeg1.gN K) 0 3)) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 1) (corr K (SCBExtGraphNeg1.gN K) 1 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 2) (corr K (SCBExtGraphNeg1.gN K) 2 3))) (K.mul (corr K (SCBExtGraphNeg1.gN K) 3 3) (corr K (SCBExtGraphNeg1.gN K) 3 3))
    = corr K (SCBExtDiag1.dT K) 3 3 := by
  rw [SCBExtGraphNeg1.gneg_30 K, SCBExtGraphNeg1.gneg_03 K, SCBExtGraphNeg1.gneg_31 K, SCBExtGraphNeg1.gneg_13 K, SCBExtGraphNeg1.gneg_32 K, SCBExtGraphNeg1.gneg_23 K, SCBExtGraphNeg1.gneg_33 K, SCBExtDiag1.diag_33 K]
  lib_ring

end

end SCBExtGraphSq1

#print axioms SCBExtGraphSq1.sq_00
#print axioms SCBExtGraphSq1.sq_01
#print axioms SCBExtGraphSq1.sq_02
#print axioms SCBExtGraphSq1.sq_03
#print axioms SCBExtGraphSq1.sq_10
#print axioms SCBExtGraphSq1.sq_11
#print axioms SCBExtGraphSq1.sq_12
#print axioms SCBExtGraphSq1.sq_13
#print axioms SCBExtGraphSq1.sq_20
#print axioms SCBExtGraphSq1.sq_21
#print axioms SCBExtGraphSq1.sq_22
#print axioms SCBExtGraphSq1.sq_23
#print axioms SCBExtGraphSq1.sq_30
#print axioms SCBExtGraphSq1.sq_31
#print axioms SCBExtGraphSq1.sq_32
#print axioms SCBExtGraphSq1.sq_33
