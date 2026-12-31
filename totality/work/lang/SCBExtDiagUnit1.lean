/-
  lang/SCBExtDiagUnit1 — SC_MAP step S4h on the exterior model (g = 1): the diagonal is a two-sided unit for the
  composition of correspondence matrices. With corr [Δ] of lang/SCBExtDiag1 and any 4 × 4 matrix M (a correspondence
  action e_a ↦ Σ_c M_(a c) e_c):
      Σ_b corr[Δ]_(a b) M_(b c) = M_(a c)                                                         (unit_l_a)
      Σ_b M_(c b) corr[Δ]_(b a) = M_(c a)                                                         (unit_r_a)
  for all digits a and all c (exterior model only; S4 stays open).
    unit_l_0, unit_r_0, unit_l_1, unit_r_1, unit_l_2, unit_r_2, unit_l_3, unit_r_3
  Lean 4 core plus lang/SCBExtDiag1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtDiag1

namespace SCBExtDiagUnit1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

theorem unit_l_0 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (corr K (SCBExtDiag1.dT K) 0 0) (M 0 c)) (K.mul (corr K (SCBExtDiag1.dT K) 0 1) (M 1 c))) (K.mul (corr K (SCBExtDiag1.dT K) 0 2) (M 2 c))) (K.mul (corr K (SCBExtDiag1.dT K) 0 3) (M 3 c)) = M 0 c := by
  rw [SCBExtDiag1.diag_00 K, SCBExtDiag1.diag_01 K, SCBExtDiag1.diag_02 K, SCBExtDiag1.diag_03 K]
  lib_ring

theorem unit_r_0 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (M c 0) (corr K (SCBExtDiag1.dT K) 0 0)) (K.mul (M c 1) (corr K (SCBExtDiag1.dT K) 1 0))) (K.mul (M c 2) (corr K (SCBExtDiag1.dT K) 2 0))) (K.mul (M c 3) (corr K (SCBExtDiag1.dT K) 3 0)) = M c 0 := by
  rw [SCBExtDiag1.diag_00 K, SCBExtDiag1.diag_10 K, SCBExtDiag1.diag_20 K, SCBExtDiag1.diag_30 K]
  lib_ring

theorem unit_l_1 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (corr K (SCBExtDiag1.dT K) 1 0) (M 0 c)) (K.mul (corr K (SCBExtDiag1.dT K) 1 1) (M 1 c))) (K.mul (corr K (SCBExtDiag1.dT K) 1 2) (M 2 c))) (K.mul (corr K (SCBExtDiag1.dT K) 1 3) (M 3 c)) = M 1 c := by
  rw [SCBExtDiag1.diag_10 K, SCBExtDiag1.diag_11 K, SCBExtDiag1.diag_12 K, SCBExtDiag1.diag_13 K]
  lib_ring

theorem unit_r_1 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (M c 0) (corr K (SCBExtDiag1.dT K) 0 1)) (K.mul (M c 1) (corr K (SCBExtDiag1.dT K) 1 1))) (K.mul (M c 2) (corr K (SCBExtDiag1.dT K) 2 1))) (K.mul (M c 3) (corr K (SCBExtDiag1.dT K) 3 1)) = M c 1 := by
  rw [SCBExtDiag1.diag_01 K, SCBExtDiag1.diag_11 K, SCBExtDiag1.diag_21 K, SCBExtDiag1.diag_31 K]
  lib_ring

theorem unit_l_2 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (corr K (SCBExtDiag1.dT K) 2 0) (M 0 c)) (K.mul (corr K (SCBExtDiag1.dT K) 2 1) (M 1 c))) (K.mul (corr K (SCBExtDiag1.dT K) 2 2) (M 2 c))) (K.mul (corr K (SCBExtDiag1.dT K) 2 3) (M 3 c)) = M 2 c := by
  rw [SCBExtDiag1.diag_20 K, SCBExtDiag1.diag_21 K, SCBExtDiag1.diag_22 K, SCBExtDiag1.diag_23 K]
  lib_ring

theorem unit_r_2 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (M c 0) (corr K (SCBExtDiag1.dT K) 0 2)) (K.mul (M c 1) (corr K (SCBExtDiag1.dT K) 1 2))) (K.mul (M c 2) (corr K (SCBExtDiag1.dT K) 2 2))) (K.mul (M c 3) (corr K (SCBExtDiag1.dT K) 3 2)) = M c 2 := by
  rw [SCBExtDiag1.diag_02 K, SCBExtDiag1.diag_12 K, SCBExtDiag1.diag_22 K, SCBExtDiag1.diag_32 K]
  lib_ring

theorem unit_l_3 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (corr K (SCBExtDiag1.dT K) 3 0) (M 0 c)) (K.mul (corr K (SCBExtDiag1.dT K) 3 1) (M 1 c))) (K.mul (corr K (SCBExtDiag1.dT K) 3 2) (M 2 c))) (K.mul (corr K (SCBExtDiag1.dT K) 3 3) (M 3 c)) = M 3 c := by
  rw [SCBExtDiag1.diag_30 K, SCBExtDiag1.diag_31 K, SCBExtDiag1.diag_32 K, SCBExtDiag1.diag_33 K]
  lib_ring

theorem unit_r_3 (M : Nat → Nat → R) (c : Nat) : K.add (K.add (K.add (K.mul (M c 0) (corr K (SCBExtDiag1.dT K) 0 3)) (K.mul (M c 1) (corr K (SCBExtDiag1.dT K) 1 3))) (K.mul (M c 2) (corr K (SCBExtDiag1.dT K) 2 3))) (K.mul (M c 3) (corr K (SCBExtDiag1.dT K) 3 3)) = M c 3 := by
  rw [SCBExtDiag1.diag_03 K, SCBExtDiag1.diag_13 K, SCBExtDiag1.diag_23 K, SCBExtDiag1.diag_33 K]
  lib_ring

end

end SCBExtDiagUnit1

#print axioms SCBExtDiagUnit1.unit_l_0
#print axioms SCBExtDiagUnit1.unit_r_0
#print axioms SCBExtDiagUnit1.unit_l_1
#print axioms SCBExtDiagUnit1.unit_r_1
#print axioms SCBExtDiagUnit1.unit_l_2
#print axioms SCBExtDiagUnit1.unit_r_2
#print axioms SCBExtDiagUnit1.unit_l_3
#print axioms SCBExtDiagUnit1.unit_r_3
