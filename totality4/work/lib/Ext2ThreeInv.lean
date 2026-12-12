/-
  lib/Ext2ThreeInv.lean — T46 shared library, cycle 591 (G311, the ∧² part of G309): ∧² invariants of a 3×3.

  Any commutative ring, M any 3×3:
    tr_ext2_sq    tr (∧²M)² = c₂² − 2c₁c₃
    det_ext2      det ∧²M = (det M)²
  Lean 4 core only, no axioms.
-/
import lib.FunctorPow

namespace LibExt2ThreeInv
open DetChain LibRing LibSum LibSemi LibMat LibDet LibDet3 LibExt2Three

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem tr_ext2_sq : trace (toSemi K) 3 (mmul (toSemi K) 3 (ext2 K M) (ext2 K M))
    = K.add (K.mul (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2)))))))) := by
  show (K.add (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0))))) K.zero))) (K.add (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))) (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))) (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0))))) K.zero))) (K.add (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1))))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))) (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1))))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) K.zero))) K.zero))) = _
  lib_ring

theorem det_ext2 : det K 3 (ext2 K M) = K.mul (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) := by
  rw [det_three]
  show (K.add (K.add (K.add (K.mul (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.mul (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1))))) (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))))) (K.mul (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0))))) (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))))) (K.neg (K.add (K.add (K.mul (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0))))) (K.mul (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1))))) (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))))) (K.mul (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))))) = _
  lib_ring

end LibExt2ThreeInv

#print axioms LibExt2ThreeInv.tr_ext2_sq
#print axioms LibExt2ThreeInv.det_ext2
