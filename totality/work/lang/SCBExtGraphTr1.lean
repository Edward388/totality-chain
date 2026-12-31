/-
  lang/SCBExtGraphTr1 — SC_MAP step S4h/S4e on the exterior model (g = 1): the class of the graph of [−1] is its own
  transpose. Swapping the factors of E × E acts on Künneth coefficients by Z^t_(b c) = (−1)^(deg b · deg c) Z_(c b)
  (Koszul sign ks); for [Γ_(−1)] of lang/SCBExtGraphNeg1
      gN_(b c) = ks_(b c) · gN_(c b)                                                                (tr_bc, 16 entries)
  so [Γ_(−1)]^t = [Γ_(−1)], as it must be for the graph of an involution (exterior model only; S4 stays open).
    ks, tr_00, tr_01, tr_02, tr_03, tr_10, tr_11, tr_12, tr_13, tr_20, tr_21, tr_22, tr_23, tr_30, tr_31, tr_32, tr_33
  Lean 4 core plus lang/SCBExtGraphNeg1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtGraphNeg1

namespace SCBExtGraphTr1

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- the Koszul sign (−1)^(deg b · deg c) on the digits 0, 1, 2, 3 of degrees 0, 1, 1, 2. -/
def ks : Nat → Nat → R
  | 0, 0 => K.one
  | 0, 1 => K.one
  | 0, 2 => K.one
  | 0, 3 => K.one
  | 0, _ + 4 => K.one
  | 1, 0 => K.one
  | 1, 1 => K.neg K.one
  | 1, 2 => K.neg K.one
  | 1, 3 => K.one
  | 1, _ + 4 => K.one
  | 2, 0 => K.one
  | 2, 1 => K.neg K.one
  | 2, 2 => K.neg K.one
  | 2, 3 => K.one
  | 2, _ + 4 => K.one
  | 3, 0 => K.one
  | 3, 1 => K.one
  | 3, 2 => K.one
  | 3, 3 => K.one
  | 3, _ + 4 => K.one
  | _ + 4, 0 => K.one
  | _ + 4, 1 => K.one
  | _ + 4, 2 => K.one
  | _ + 4, 3 => K.one
  | _ + 4, _ + 4 => K.one

theorem tr_00 : SCBExtGraphNeg1.gN K 0 0 = K.mul (ks K 0 0) (SCBExtGraphNeg1.gN K 0 0) := by
  show K.mul K.zero K.one = K.mul K.one (K.mul K.zero K.one)
  lib_ring

theorem tr_01 : SCBExtGraphNeg1.gN K 0 1 = K.mul (ks K 0 1) (SCBExtGraphNeg1.gN K 1 0) := by
  show K.mul K.zero (K.neg K.one) = K.mul K.one (K.mul K.zero K.one)
  lib_ring

theorem tr_02 : SCBExtGraphNeg1.gN K 0 2 = K.mul (ks K 0 2) (SCBExtGraphNeg1.gN K 2 0) := by
  show K.mul K.zero (K.neg K.one) = K.mul K.one (K.mul K.zero K.one)
  lib_ring

theorem tr_03 : SCBExtGraphNeg1.gN K 0 3 = K.mul (ks K 0 3) (SCBExtGraphNeg1.gN K 3 0) := by
  show K.mul K.one K.one = K.mul K.one (K.mul K.one K.one)
  lib_ring

theorem tr_10 : SCBExtGraphNeg1.gN K 1 0 = K.mul (ks K 1 0) (SCBExtGraphNeg1.gN K 0 1) := by
  show K.mul K.zero K.one = K.mul K.one (K.mul K.zero (K.neg K.one))
  lib_ring

theorem tr_11 : SCBExtGraphNeg1.gN K 1 1 = K.mul (ks K 1 1) (SCBExtGraphNeg1.gN K 1 1) := by
  show K.mul K.zero (K.neg K.one) = K.mul (K.neg K.one) (K.mul K.zero (K.neg K.one))
  lib_ring

theorem tr_12 : SCBExtGraphNeg1.gN K 1 2 = K.mul (ks K 1 2) (SCBExtGraphNeg1.gN K 2 1) := by
  show K.mul (K.neg K.one) (K.neg K.one) = K.mul (K.neg K.one) (K.mul K.one (K.neg K.one))
  lib_ring

theorem tr_13 : SCBExtGraphNeg1.gN K 1 3 = K.mul (ks K 1 3) (SCBExtGraphNeg1.gN K 3 1) := by
  show K.mul K.zero K.one = K.mul K.one (K.mul K.zero (K.neg K.one))
  lib_ring

theorem tr_20 : SCBExtGraphNeg1.gN K 2 0 = K.mul (ks K 2 0) (SCBExtGraphNeg1.gN K 0 2) := by
  show K.mul K.zero K.one = K.mul K.one (K.mul K.zero (K.neg K.one))
  lib_ring

theorem tr_21 : SCBExtGraphNeg1.gN K 2 1 = K.mul (ks K 2 1) (SCBExtGraphNeg1.gN K 1 2) := by
  show K.mul K.one (K.neg K.one) = K.mul (K.neg K.one) (K.mul (K.neg K.one) (K.neg K.one))
  lib_ring

theorem tr_22 : SCBExtGraphNeg1.gN K 2 2 = K.mul (ks K 2 2) (SCBExtGraphNeg1.gN K 2 2) := by
  show K.mul K.zero (K.neg K.one) = K.mul (K.neg K.one) (K.mul K.zero (K.neg K.one))
  lib_ring

theorem tr_23 : SCBExtGraphNeg1.gN K 2 3 = K.mul (ks K 2 3) (SCBExtGraphNeg1.gN K 3 2) := by
  show K.mul K.zero K.one = K.mul K.one (K.mul K.zero (K.neg K.one))
  lib_ring

theorem tr_30 : SCBExtGraphNeg1.gN K 3 0 = K.mul (ks K 3 0) (SCBExtGraphNeg1.gN K 0 3) := by
  show K.mul K.one K.one = K.mul K.one (K.mul K.one K.one)
  lib_ring

theorem tr_31 : SCBExtGraphNeg1.gN K 3 1 = K.mul (ks K 3 1) (SCBExtGraphNeg1.gN K 1 3) := by
  show K.mul K.zero (K.neg K.one) = K.mul K.one (K.mul K.zero K.one)
  lib_ring

theorem tr_32 : SCBExtGraphNeg1.gN K 3 2 = K.mul (ks K 3 2) (SCBExtGraphNeg1.gN K 2 3) := by
  show K.mul K.zero (K.neg K.one) = K.mul K.one (K.mul K.zero K.one)
  lib_ring

theorem tr_33 : SCBExtGraphNeg1.gN K 3 3 = K.mul (ks K 3 3) (SCBExtGraphNeg1.gN K 3 3) := by
  show K.mul K.zero K.one = K.mul K.one (K.mul K.zero K.one)
  lib_ring

end

end SCBExtGraphTr1

#print axioms SCBExtGraphTr1.ks
#print axioms SCBExtGraphTr1.tr_00
#print axioms SCBExtGraphTr1.tr_01
#print axioms SCBExtGraphTr1.tr_02
#print axioms SCBExtGraphTr1.tr_03
#print axioms SCBExtGraphTr1.tr_10
#print axioms SCBExtGraphTr1.tr_11
#print axioms SCBExtGraphTr1.tr_12
#print axioms SCBExtGraphTr1.tr_13
#print axioms SCBExtGraphTr1.tr_20
#print axioms SCBExtGraphTr1.tr_21
#print axioms SCBExtGraphTr1.tr_22
#print axioms SCBExtGraphTr1.tr_23
#print axioms SCBExtGraphTr1.tr_30
#print axioms SCBExtGraphTr1.tr_31
#print axioms SCBExtGraphTr1.tr_32
#print axioms SCBExtGraphTr1.tr_33
