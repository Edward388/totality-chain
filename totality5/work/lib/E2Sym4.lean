/-
  lib/E2Sym4.lean — T46 shared library, cycle 619 (G354): x² coefficient of Sym⁴.

  Any commutative ring:
    e2_five    5×5: e₂ = sum of principal 2×2 minors
    e2_sym4    A 2×2, t = tr A, d = det A: e₂(Sym⁴A) = d t⁶ − 5d²t⁴ + 7d³t² − 2d⁴
  Lean 4 core only, no axioms.
-/
import lib.E2Pow

namespace LibE2Sym4
open DetChain LibRing LibCharQuad

variable {R : Type} (K : CRing R)

theorem e2_five (M : Nat → Nat → R) : e2 K 5 M = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 0 0) (M 4 4)) (K.neg (K.mul (M 0 4) (M 4 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 1 1) (M 4 4)) (K.neg (K.mul (M 1 4) (M 4 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2))))) (K.add (K.mul (M 2 2) (M 4 4)) (K.neg (K.mul (M 2 4) (M 4 2))))) (K.add (K.mul (M 3 3) (M 4 4)) (K.neg (K.mul (M 3 4) (M 4 3))))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 4 4) K.zero)) (K.neg K.zero)) (K.mul (M 3 3) (K.add (M 4 4) K.zero))) (K.neg (K.add (K.mul (M 3 4) (M 4 3)) K.zero))) (K.mul (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) (K.add (K.mul (M 2 4) (M 4 2)) K.zero)))) (K.mul (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))))) (K.neg (K.add (K.mul (M 1 2) (M 2 1)) (K.add (K.mul (M 1 3) (M 3 1)) (K.add (K.mul (M 1 4) (M 4 1)) K.zero))))) (K.mul (M 0 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))))) (K.neg (K.add (K.mul (M 0 1) (M 1 0)) (K.add (K.mul (M 0 2) (M 2 0)) (K.add (K.mul (M 0 3) (M 3 0)) (K.add (K.mul (M 0 4) (M 4 0)) K.zero)))))) = _
  lib_ring

theorem e2_sym4 (A : Nat → Nat → R) : e2 K 5 (LibSym22.S4 K A) = (K.add (K.add (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1)))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))))))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) := by
  rw [e2_five]
  dsimp only [LibSym22.S4, Nat.beq, cond]
  lib_ring

end LibE2Sym4

#print axioms LibE2Sym4.e2_five
#print axioms LibE2Sym4.e2_sym4
