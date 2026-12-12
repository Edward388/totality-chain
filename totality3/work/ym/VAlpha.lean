/-
  ym/VAlpha — T45, G56e-4b5f (a): α_L as a computable sparse list (two monomials per k), val = VXL.alphaL.
  Lean 4 core only, no axioms.
-/
import ym.VXL

namespace VAlpha

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : CRing R)

def two (n a b : Nat) : List (Nat × Nat × (Nat × Nat)) :=
  [(a * a, n - a * a, (1, 0)), (b * b, n - b * b, (0, 1))]

def aterms (L n : Nat) : Nat → List (Nat × Nat × (Nat × Nat))
  | 0 => []
  | m + 1 => aterms L n m ++ two n (CgSplit.dist (2 * m) L) (CgSplit.dist (2 * m) (L + 1))

theorem val_two (Z : R) (n a b : Nat) :
    val K Z K.one (two n a b) = VXL.sub K (LibRing.pw K Z (a * a)) (LibRing.pw K Z (b * b)) := by
  have c1 : cN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  have c0 : cN K 0 = K.zero := rfl
  unfold two
  rw [VXL.val_cons, VXL.val_cons, VXL.val_nil, VRcLink.pw_one, VRcLink.pw_one]
  unfold ev0 VXL.sub
  rw [c1, c0]
  generalize LibRing.pw K Z (a * a) = P; generalize LibRing.pw K Z (b * b) = Q
  lib_ring

theorem val_aterms (Z : R) (L n : Nat) : ∀ m,
    val K Z K.one (aterms L n m) = QBinom.sumN K (fun k =>
      VXL.sub K (LibRing.pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L))
        (LibRing.pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1)))) m
  | 0 => rfl
  | m + 1 => by
    show val K Z K.one (aterms L n m ++ two n _ _) = K.add _ _
    rw [VXL.val_app, val_two, val_aterms Z L n m]

theorem val_alpha (Z : R) (L n : Nat) : val K Z K.one (aterms L n (L + 1)) = VXL.alphaL K Z L :=
  val_aterms K Z L n (L + 1)

end VAlpha

#print axioms VAlpha.val_two
#print axioms VAlpha.val_aterms
#print axioms VAlpha.val_alpha
