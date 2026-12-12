/-
  ym/VBeta — T45, G56e-4b5f (a): β_L = A_L(0) as a computable sparse list (two monomials per k),
  val = VXL.AL Z L 0.  Lean 4 core only, no axioms.
-/
import ym.VAlpha

namespace VBeta

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : CRing R)

def two (n a b : Nat) : List (Nat × Nat × (Nat × Nat)) :=
  [(a * a, n - a * a, (0, a * a)), (b * b, n - b * b, (b * b, 0))]

def bterms (L n : Nat) : Nat → List (Nat × Nat × (Nat × Nat))
  | 0 => []
  | m + 1 => bterms L n m ++ two n (CgSplit.dist (2 * m) L) (CgSplit.dist (2 * m) (L + 1))

theorem val_two (Z : R) (n a b : Nat) :
    val K Z K.one (two n a b) =
      VXL.sub K (K.mul (VXL.sub K (cN K (0 * 0)) (cN K (a * a))) (LibRing.pw K Z (a * a)))
        (K.mul (VXL.sub K (cN K (0 * 0)) (cN K (b * b))) (LibRing.pw K Z (b * b))) := by
  have c0 : cN K (0 * 0) = K.zero := rfl
  have c0' : cN K 0 = K.zero := rfl
  unfold two
  rw [VXL.val_cons, VXL.val_cons, VXL.val_nil, VRcLink.pw_one, VRcLink.pw_one]
  unfold ev0 VXL.sub
  rw [c0]
  try rw [c0']
  generalize LibRing.pw K Z (a * a) = P; generalize LibRing.pw K Z (b * b) = Q
  generalize cN K (a * a) = u; generalize cN K (b * b) = v
  lib_ring

theorem val_bterms (Z : R) (L n : Nat) : ∀ m,
    val K Z K.one (bterms L n m) = QBinom.sumN K (fun k =>
      VXL.sub K (K.mul (VXL.sub K (cN K (0 * 0)) (cN K (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)))
          (LibRing.pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)))
        (K.mul (VXL.sub K (cN K (0 * 0)) (cN K (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))))
          (LibRing.pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))))) m
  | 0 => rfl
  | m + 1 => by
    show val K Z K.one (bterms L n m ++ two n _ _) = K.add _ _
    rw [VXL.val_app, val_two, val_bterms Z L n m]

theorem val_beta (Z : R) (L n : Nat) : val K Z K.one (bterms L n (L + 1)) = VXL.AL K Z L 0 :=
  val_bterms K Z L n (L + 1)

end VBeta

#print axioms VBeta.val_two
#print axioms VBeta.val_bterms
#print axioms VBeta.val_beta
