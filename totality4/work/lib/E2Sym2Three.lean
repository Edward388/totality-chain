/-
  lib/E2Sym2Three.lean — T46 shared library, cycle 615 (G361): the x² coefficient of Sym² (3×3).

  Any commutative ring, M 3×3, c₁ = tr M, c₂ = sum of principal 2×2 minors, c₃ = det M:
    e2_six       6×6: e₂ = sum of principal 2×2 minors
    e2_sym2_3    e₂(Sym²M) = c₁²c₂ − c₂² − c₁c₃
  Lean 4 core only, no axioms.
-/
import lib.E2Dsum

namespace LibE2Sym2Three
open DetChain LibRing LibCharQuad

variable {R : Type} (K : CRing R)

theorem e2_six (M : Nat → Nat → R) : e2 K 6 M = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 0 0) (M 4 4)) (K.neg (K.mul (M 0 4) (M 4 0))))) (K.add (K.mul (M 0 0) (M 5 5)) (K.neg (K.mul (M 0 5) (M 5 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 1 1) (M 4 4)) (K.neg (K.mul (M 1 4) (M 4 1))))) (K.add (K.mul (M 1 1) (M 5 5)) (K.neg (K.mul (M 1 5) (M 5 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2))))) (K.add (K.mul (M 2 2) (M 4 4)) (K.neg (K.mul (M 2 4) (M 4 2))))) (K.add (K.mul (M 2 2) (M 5 5)) (K.neg (K.mul (M 2 5) (M 5 2))))) (K.add (K.mul (M 3 3) (M 4 4)) (K.neg (K.mul (M 3 4) (M 4 3))))) (K.add (K.mul (M 3 3) (M 5 5)) (K.neg (K.mul (M 3 5) (M 5 3))))) (K.add (K.mul (M 4 4) (M 5 5)) (K.neg (K.mul (M 4 5) (M 5 4))))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 5 5) K.zero)) (K.neg K.zero)) (K.mul (M 4 4) (K.add (M 5 5) K.zero))) (K.neg (K.add (K.mul (M 4 5) (M 5 4)) K.zero))) (K.mul (M 3 3) (K.add (M 4 4) (K.add (M 5 5) K.zero)))) (K.neg (K.add (K.mul (M 3 4) (M 4 3)) (K.add (K.mul (M 3 5) (M 5 3)) K.zero)))) (K.mul (M 2 2) (K.add (M 3 3) (K.add (M 4 4) (K.add (M 5 5) K.zero))))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) (K.add (K.mul (M 2 4) (M 4 2)) (K.add (K.mul (M 2 5) (M 5 2)) K.zero))))) (K.mul (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) (K.add (M 5 5) K.zero)))))) (K.neg (K.add (K.mul (M 1 2) (M 2 1)) (K.add (K.mul (M 1 3) (M 3 1)) (K.add (K.mul (M 1 4) (M 4 1)) (K.add (K.mul (M 1 5) (M 5 1)) K.zero)))))) (K.mul (M 0 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) (K.add (M 5 5) K.zero))))))) (K.neg (K.add (K.mul (M 0 1) (M 1 0)) (K.add (K.mul (M 0 2) (M 2 0)) (K.add (K.mul (M 0 3) (M 3 0)) (K.add (K.mul (M 0 4) (M 4 0)) (K.add (K.mul (M 0 5) (M 5 0)) K.zero))))))) = _
  lib_ring

theorem e2_sym2_3 (M : Nat → Nat → R) : e2 K 6 (LibSym2Three.sym2 K M) = (K.add (K.add (K.mul (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (M 0 0) (M 1 1)) (M 2 2))) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))) (K.neg (K.mul (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))))) (K.neg (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2)))))))) := by
  rw [e2_six]
  dsimp only [LibSym2Three.sym2, Nat.beq, cond]
  lib_ring

end LibE2Sym2Three

#print axioms LibE2Sym2Three.e2_six
#print axioms LibE2Sym2Three.e2_sym2_3
