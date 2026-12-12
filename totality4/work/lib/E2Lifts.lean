/-
  lib/E2Lifts.lean — T46 shared library, cycle 617 (G350–G352): x² coefficient e₂ of functorial lifts.

  Any commutative ring, A 2×2 (t = tr A, d = det A), M 3×3:
    e2_sym2    e₂(Sym²A) = d t² − d²
    e2_sym3    e₂(Sym³A) = d t⁴ − 3 d² t² + 2 d³
    e2_ext2    e₂(∧²M) = tr M · det M
  (Closed form of E2Small + entrywise expansion.)
  Lean 4 core only, no axioms.
-/
import lib.E2Kron
import lib.E2Small

namespace LibE2Lifts
open DetChain LibRing LibSum LibSemi LibMat LibCharQuad

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem e2_sym2 : e2 K 3 (LibSym2.s2 K A)
    = K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))))
        (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) := by
  rw [LibE2Small.e2_three]
  dsimp only [LibSym2.s2, Nat.beq, cond]
  lib_ring

theorem e2_sym3 : e2 K 4 (LibSym3.s3 K A)
    = K.add (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
          (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))))
        (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
          (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
        (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) := by
  rw [LibE2Small.e2_four]
  dsimp only [LibSym3.s3, Nat.beq, cond]
  lib_ring

theorem e2_ext2 (M : Nat → Nat → R) : e2 K 3 (LibExt2Three.ext2 K M)
    = K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2))
        (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1)))
          (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) := by
  rw [LibE2Small.e2_three]
  dsimp only [LibExt2Three.ext2, Nat.beq, cond]
  lib_ring

end LibE2Lifts

#print axioms LibE2Lifts.e2_sym2
#print axioms LibE2Lifts.e2_sym3
#print axioms LibE2Lifts.e2_ext2
