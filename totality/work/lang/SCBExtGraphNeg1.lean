/-
  lang/SCBExtGraphNeg1 — SC_MAP step S4h on the exterior model (g = 1): the graph of [−1] acts as [−1]^*. Twisting
  the Künneth coefficients of the diagonal (lang/SCBExtDiag1.dT) by the sign of [−1]^* on the second factor,
      [Γ_(−1)] = x y ⊗ 1 − y ⊗ x' + x ⊗ y' + 1 ⊗ x' y'                                              (gN)
  and the correspondence action of lang/SCBFourExp1 satisfies, for any Z and any column weights s,
      corr (Z · s) a c = corr Z a c · s_c                                                           (corr_scale)
  so corr [Γ_(−1)] a c = δ_(a,c) n_c with n = (1, −1, −1, 1) the sign of [−1]^* on Λ(x, y) (gneg_ac, 16 entries):
  for an elliptic curve the graph of the algebraic map [−1] acts as [−1]^* on the exterior model.
    sg, gN, corr_scale, graph_acts, gneg_00, gneg_01, gneg_02, gneg_03, gneg_10, gneg_11, gneg_12, gneg_13, gneg_20, gneg_21, gneg_22, gneg_23, gneg_30, gneg_31, gneg_32, gneg_33
  Lean 4 core plus lang/SCBExtDiag1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtDiag1

namespace SCBExtGraphNeg1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- the sign of [−1]^* on the digits 0, 1, 2, 3 (1, x, y, x ∧ y). -/
def sg : Nat → R
  | 0 => K.one
  | 1 => K.neg K.one
  | 2 => K.neg K.one
  | _ + 3 => K.one

/-- the Künneth coefficients of the graph of [−1]. -/
def gN (b c : Nat) : R := K.mul (SCBExtDiag1.dT K b c) (sg K c)

/-- **Column weights pass through the correspondence action.** -/
theorem corr_scale (Z : Nat → Nat → R) (s : Nat → R) (a c : Nat) :
    corr K (fun b c' => K.mul (Z b c') (s c')) a c = K.mul (corr K Z a c) (s c) := by
  show K.add (K.add (K.add (K.mul (K.mul (is3 K (pr a 0)) (bmS K [a, 0] [0, c])) (K.mul (Z 0 c) (s c))) (K.mul (K.mul (is3 K (pr a 1)) (bmS K [a, 0] [1, c])) (K.mul (Z 1 c) (s c)))) (K.mul (K.mul (is3 K (pr a 2)) (bmS K [a, 0] [2, c])) (K.mul (Z 2 c) (s c)))) (K.mul (K.mul (is3 K (pr a 3)) (bmS K [a, 0] [3, c])) (K.mul (Z 3 c) (s c))) = K.mul (K.add (K.add (K.add (K.mul (K.mul (is3 K (pr a 0)) (bmS K [a, 0] [0, c])) (Z 0 c)) (K.mul (K.mul (is3 K (pr a 1)) (bmS K [a, 0] [1, c])) (Z 1 c))) (K.mul (K.mul (is3 K (pr a 2)) (bmS K [a, 0] [2, c])) (Z 2 c))) (K.mul (K.mul (is3 K (pr a 3)) (bmS K [a, 0] [3, c])) (Z 3 c))) (s c)
  lib_ring

/-- **The graph of [−1] acts as the diagonal followed by [−1]^*.** -/
theorem graph_acts (a c : Nat) : corr K (gN K) a c = K.mul (corr K (SCBExtDiag1.dT K) a c) (sg K c) :=
  corr_scale K (SCBExtDiag1.dT K) (sg K) a c

theorem gneg_00 : corr K (gN K) 0 0 = K.one := by
  rw [graph_acts K 0 0, SCBExtDiag1.diag_00 K]
  show K.mul K.one K.one = K.one
  lib_ring

theorem gneg_01 : corr K (gN K) 0 1 = K.zero := by
  rw [graph_acts K 0 1, SCBExtDiag1.diag_01 K]
  show K.mul K.zero (K.neg K.one) = K.zero
  lib_ring

theorem gneg_02 : corr K (gN K) 0 2 = K.zero := by
  rw [graph_acts K 0 2, SCBExtDiag1.diag_02 K]
  show K.mul K.zero (K.neg K.one) = K.zero
  lib_ring

theorem gneg_03 : corr K (gN K) 0 3 = K.zero := by
  rw [graph_acts K 0 3, SCBExtDiag1.diag_03 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem gneg_10 : corr K (gN K) 1 0 = K.zero := by
  rw [graph_acts K 1 0, SCBExtDiag1.diag_10 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem gneg_11 : corr K (gN K) 1 1 = (K.neg K.one) := by
  rw [graph_acts K 1 1, SCBExtDiag1.diag_11 K]
  show K.mul K.one (K.neg K.one) = (K.neg K.one)
  lib_ring

theorem gneg_12 : corr K (gN K) 1 2 = K.zero := by
  rw [graph_acts K 1 2, SCBExtDiag1.diag_12 K]
  show K.mul K.zero (K.neg K.one) = K.zero
  lib_ring

theorem gneg_13 : corr K (gN K) 1 3 = K.zero := by
  rw [graph_acts K 1 3, SCBExtDiag1.diag_13 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem gneg_20 : corr K (gN K) 2 0 = K.zero := by
  rw [graph_acts K 2 0, SCBExtDiag1.diag_20 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem gneg_21 : corr K (gN K) 2 1 = K.zero := by
  rw [graph_acts K 2 1, SCBExtDiag1.diag_21 K]
  show K.mul K.zero (K.neg K.one) = K.zero
  lib_ring

theorem gneg_22 : corr K (gN K) 2 2 = (K.neg K.one) := by
  rw [graph_acts K 2 2, SCBExtDiag1.diag_22 K]
  show K.mul K.one (K.neg K.one) = (K.neg K.one)
  lib_ring

theorem gneg_23 : corr K (gN K) 2 3 = K.zero := by
  rw [graph_acts K 2 3, SCBExtDiag1.diag_23 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem gneg_30 : corr K (gN K) 3 0 = K.zero := by
  rw [graph_acts K 3 0, SCBExtDiag1.diag_30 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem gneg_31 : corr K (gN K) 3 1 = K.zero := by
  rw [graph_acts K 3 1, SCBExtDiag1.diag_31 K]
  show K.mul K.zero (K.neg K.one) = K.zero
  lib_ring

theorem gneg_32 : corr K (gN K) 3 2 = K.zero := by
  rw [graph_acts K 3 2, SCBExtDiag1.diag_32 K]
  show K.mul K.zero (K.neg K.one) = K.zero
  lib_ring

theorem gneg_33 : corr K (gN K) 3 3 = K.one := by
  rw [graph_acts K 3 3, SCBExtDiag1.diag_33 K]
  show K.mul K.one K.one = K.one
  lib_ring

end

end SCBExtGraphNeg1

#print axioms SCBExtGraphNeg1.sg
#print axioms SCBExtGraphNeg1.gN
#print axioms SCBExtGraphNeg1.corr_scale
#print axioms SCBExtGraphNeg1.graph_acts
#print axioms SCBExtGraphNeg1.gneg_00
#print axioms SCBExtGraphNeg1.gneg_01
#print axioms SCBExtGraphNeg1.gneg_02
#print axioms SCBExtGraphNeg1.gneg_03
#print axioms SCBExtGraphNeg1.gneg_10
#print axioms SCBExtGraphNeg1.gneg_11
#print axioms SCBExtGraphNeg1.gneg_12
#print axioms SCBExtGraphNeg1.gneg_13
#print axioms SCBExtGraphNeg1.gneg_20
#print axioms SCBExtGraphNeg1.gneg_21
#print axioms SCBExtGraphNeg1.gneg_22
#print axioms SCBExtGraphNeg1.gneg_23
#print axioms SCBExtGraphNeg1.gneg_30
#print axioms SCBExtGraphNeg1.gneg_31
#print axioms SCBExtGraphNeg1.gneg_32
#print axioms SCBExtGraphNeg1.gneg_33
