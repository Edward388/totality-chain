/-
  lang/SCBExtDiag1 — SC_MAP steps S4e/S4h on the exterior model (g = 1): the class of the diagonal acts as the
  identity. On Λ(x, y) ⊗ Λ(x', y') (digit pairs [b, c] of lang/SCBExtMul) the class
      [Δ] = x y ⊗ 1 + y ⊗ x' − x ⊗ y' + 1 ⊗ x' y'                                              (dT)
  acts through the correspondence action of lang/SCBFourExp1 (corr: p_2_*(p_1^* e_a · Z)) as the identity matrix
      corr [Δ] a c = δ_(a,c),  a, c ∈ {0, 1, 2, 3}                                         (diag_ac, 16 entries)
  so for an elliptic curve the hypothesis DiagAx of lang/SCBDef (the diagonal acts as the identity) holds on the
  exterior model with an explicit Künneth decomposition of [Δ] (its algebraicity is that of the diagonal, a
  subvariety).
    dT, diag_00, diag_01, diag_02, diag_03, diag_10, diag_11, diag_12, diag_13, diag_20, diag_21, diag_22, diag_23, diag_30, diag_31, diag_32, diag_33
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBExtDiag1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- the Künneth coefficients of the diagonal class. -/
def dT : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.one
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => K.neg K.one
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.one
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.one
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, 0 => K.zero
  | _ + 4, 1 => K.zero
  | _ + 4, 2 => K.zero
  | _ + 4, 3 => K.zero
  | _ + 4, _ + 4 => K.zero

theorem diag_00 : corr K (dT K) 0 0 = K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) = K.one
  lib_ring

theorem diag_01 : corr K (dT K) 0 1 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_02 : corr K (dT K) 0 2 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_03 : corr K (dT K) 0 3 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_10 : corr K (dT K) 1 0 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) = K.zero
  lib_ring

theorem diag_11 : corr K (dT K) 1 1 = K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.one
  lib_ring

theorem diag_12 : corr K (dT K) 1 2 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_13 : corr K (dT K) 1 3 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_20 : corr K (dT K) 2 0 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) = K.zero
  lib_ring

theorem diag_21 : corr K (dT K) 2 1 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_22 : corr K (dT K) 2 2 = K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.one
  lib_ring

theorem diag_23 : corr K (dT K) 2 3 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_30 : corr K (dT K) 3 0 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) = K.zero
  lib_ring

theorem diag_31 : corr K (dT K) 3 1 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_32 : corr K (dT K) 3 2 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem diag_33 : corr K (dT K) 3 3 = K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.one
  lib_ring

end

end SCBExtDiag1

#print axioms SCBExtDiag1.dT
#print axioms SCBExtDiag1.diag_00
#print axioms SCBExtDiag1.diag_01
#print axioms SCBExtDiag1.diag_02
#print axioms SCBExtDiag1.diag_03
#print axioms SCBExtDiag1.diag_10
#print axioms SCBExtDiag1.diag_11
#print axioms SCBExtDiag1.diag_12
#print axioms SCBExtDiag1.diag_13
#print axioms SCBExtDiag1.diag_20
#print axioms SCBExtDiag1.diag_21
#print axioms SCBExtDiag1.diag_22
#print axioms SCBExtDiag1.diag_23
#print axioms SCBExtDiag1.diag_30
#print axioms SCBExtDiag1.diag_31
#print axioms SCBExtDiag1.diag_32
#print axioms SCBExtDiag1.diag_33
