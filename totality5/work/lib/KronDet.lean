/-
  lib/KronDet.lean — T46 shared library, cycle 445 (G107): determinant of the Kronecker product 2×2 ⊗ 2×2.

    k4 A B         A⊗B as 4×4 (rows 0,1,2,3 = (0,0),(0,1),(1,0),(1,1))
    det_kron4      det (A⊗B) = (det A)² (det B)²
  (Expanded with Det4.det_four, then lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.Det4

namespace LibKronDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDet4

variable {R : Type} (K : CRing R)

def hi (p : Nat) : Nat := cond (Nat.blt p 2) 0 1
def lo (p : Nat) : Nat := cond (Nat.beq p 1) 1 (cond (Nat.beq p 3) 1 0)

def k4 (A B : Nat → Nat → R) : Nat → Nat → R := fun p q => K.mul (A (hi p) (hi q)) (B (lo p) (lo q))

/-- **det(A⊗B) = (det A)²(det B)².** -/
theorem det_kron4 (A B : Nat → Nat → R) :
    det K 4 (k4 K A B) = K.mul (K.mul (det K 2 A) (det K 2 A)) (K.mul (det K 2 B) (det K 2 B)) := by
  rw [det_four, det_two K A, det_two K B]
  show K.add (K.add (K.add (K.add K.zero (K.mul (K.mul K.one (K.mul (A 0 0) (B 0 0))) (K.add (K.add (K.add (K.mul (K.mul (K.mul (A 0 0) (B 1 1)) (K.mul (A 1 1) (B 0 0))) (K.mul (A 1 1) (B 1 1))) (K.mul (K.mul (K.mul (A 0 1) (B 1 0)) (K.mul (A 1 1) (B 0 1))) (K.mul (A 1 0) (B 1 1)))) (K.mul (K.mul (K.mul (A 0 1) (B 1 1)) (K.mul (A 1 0) (B 0 1))) (K.mul (A 1 1) (B 1 0)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul (A 0 1) (B 1 1)) (K.mul (A 1 1) (B 0 0))) (K.mul (A 1 0) (B 1 1))) (K.mul (K.mul (K.mul (A 0 0) (B 1 1)) (K.mul (A 1 1) (B 0 1))) (K.mul (A 1 1) (B 1 0)))) (K.mul (K.mul (K.mul (A 0 1) (B 1 0)) (K.mul (A 1 0) (B 0 1))) (K.mul (A 1 1) (B 1 1)))))))) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.mul (A 0 0) (B 0 1))) (K.add (K.add (K.add (K.mul (K.mul (K.mul (A 0 0) (B 1 0)) (K.mul (A 1 1) (B 0 0))) (K.mul (A 1 1) (B 1 1))) (K.mul (K.mul (K.mul (A 0 1) (B 1 0)) (K.mul (A 1 1) (B 0 1))) (K.mul (A 1 0) (B 1 0)))) (K.mul (K.mul (K.mul (A 0 1) (B 1 1)) (K.mul (A 1 0) (B 0 0))) (K.mul (A 1 1) (B 1 0)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul (A 0 1) (B 1 1)) (K.mul (A 1 1) (B 0 0))) (K.mul (A 1 0) (B 1 0))) (K.mul (K.mul (K.mul (A 0 0) (B 1 0)) (K.mul (A 1 1) (B 0 1))) (K.mul (A 1 1) (B 1 0)))) (K.mul (K.mul (K.mul (A 0 1) (B 1 0)) (K.mul (A 1 0) (B 0 0))) (K.mul (A 1 1) (B 1 1)))))))) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (A 0 1) (B 0 0))) (K.add (K.add (K.add (K.mul (K.mul (K.mul (A 0 0) (B 1 0)) (K.mul (A 1 0) (B 0 1))) (K.mul (A 1 1) (B 1 1))) (K.mul (K.mul (K.mul (A 0 0) (B 1 1)) (K.mul (A 1 1) (B 0 1))) (K.mul (A 1 0) (B 1 0)))) (K.mul (K.mul (K.mul (A 0 1) (B 1 1)) (K.mul (A 1 0) (B 0 0))) (K.mul (A 1 0) (B 1 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul (A 0 1) (B 1 1)) (K.mul (A 1 0) (B 0 1))) (K.mul (A 1 0) (B 1 0))) (K.mul (K.mul (K.mul (A 0 0) (B 1 0)) (K.mul (A 1 1) (B 0 1))) (K.mul (A 1 0) (B 1 1)))) (K.mul (K.mul (K.mul (A 0 0) (B 1 1)) (K.mul (A 1 0) (B 0 0))) (K.mul (A 1 1) (B 1 1)))))))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (A 0 1) (B 0 1))) (K.add (K.add (K.add (K.mul (K.mul (K.mul (A 0 0) (B 1 0)) (K.mul (A 1 0) (B 0 1))) (K.mul (A 1 1) (B 1 0))) (K.mul (K.mul (K.mul (A 0 0) (B 1 1)) (K.mul (A 1 1) (B 0 0))) (K.mul (A 1 0) (B 1 0)))) (K.mul (K.mul (K.mul (A 0 1) (B 1 0)) (K.mul (A 1 0) (B 0 0))) (K.mul (A 1 0) (B 1 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul (A 0 1) (B 1 0)) (K.mul (A 1 0) (B 0 1))) (K.mul (A 1 0) (B 1 0))) (K.mul (K.mul (K.mul (A 0 0) (B 1 0)) (K.mul (A 1 1) (B 0 0))) (K.mul (A 1 0) (B 1 1)))) (K.mul (K.mul (K.mul (A 0 0) (B 1 1)) (K.mul (A 1 0) (B 0 0))) (K.mul (A 1 1) (B 1 0))))))) = K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))))
  lib_ring

end LibKronDet

#print axioms LibKronDet.det_kron4
