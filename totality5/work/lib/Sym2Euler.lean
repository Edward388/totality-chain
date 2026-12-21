/-
  lib/Sym2Euler.lean — T46 shared library, cycle 451 (G119): local factor of the symmetric square.

  Any commutative ring, A 2×2, t = tr A, d = det A:
    im3 A x        I − x·Sym²A
    det_sym2_euler det(I − x Sym²A) = 1 − (t² − d)x + d(t² − d)x² − d³x³
  (The same polynomial as agent1 lang/Sym2Local.sym2_poly, as a determinant; expanded with Det3.det_three, then lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.TensorSatake

namespace LibSym2Euler
open DetChain LibRing LibDet LibDet3 LibSym2

variable {R : Type} (K : CRing R)

def im3 (A : Nat → Nat → R) (x : R) : Nat → Nat → R := fun i j => K.add (idM K i j) (K.neg (K.mul x (s2 K A i j)))

/-- **det(I − x Sym²A) = 1 − (t² − d)x + d(t² − d)x² − d³x³.** -/
theorem det_sym2_euler (A : Nat → Nat → R) (x : R) :
    det K 3 (im3 K A x) = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) x))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul x x))) (K.neg (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul x x) x))) := by
  rw [det_three]
  show K.add (K.add (K.add (K.mul (K.mul (K.add K.one (K.neg (K.mul x (K.mul (A 0 0) (A 0 0))))) (K.add K.one (K.neg (K.mul x (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))))) (K.add K.one (K.neg (K.mul x (K.mul (A 1 1) (A 1 1)))))) (K.mul (K.mul (K.add K.zero (K.neg (K.mul x (K.mul (A 0 0) (A 0 1))))) (K.add K.zero (K.neg (K.mul x (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))))) (K.add K.zero (K.neg (K.mul x (K.mul (A 1 0) (A 1 0))))))) (K.mul (K.mul (K.add K.zero (K.neg (K.mul x (K.mul (A 0 1) (A 0 1))))) (K.add K.zero (K.neg (K.mul x (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))))) (K.add K.zero (K.neg (K.mul x (K.mul (A 1 0) (A 1 1))))))) (K.neg (K.add (K.add (K.mul (K.mul (K.add K.zero (K.neg (K.mul x (K.mul (A 0 1) (A 0 1))))) (K.add K.one (K.neg (K.mul x (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))))) (K.add K.zero (K.neg (K.mul x (K.mul (A 1 0) (A 1 0)))))) (K.mul (K.mul (K.add K.one (K.neg (K.mul x (K.mul (A 0 0) (A 0 0))))) (K.add K.zero (K.neg (K.mul x (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))))) (K.add K.zero (K.neg (K.mul x (K.mul (A 1 0) (A 1 1))))))) (K.mul (K.mul (K.add K.zero (K.neg (K.mul x (K.mul (A 0 0) (A 0 1))))) (K.add K.zero (K.neg (K.mul x (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))))) (K.add K.one (K.neg (K.mul x (K.mul (A 1 1) (A 1 1)))))))) = _
  lib_ring

end LibSym2Euler

#print axioms LibSym2Euler.det_sym2_euler
