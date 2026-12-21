/-
  lib/E3Small.lean — T46 shared library, cycle 619 (G379): closed form of e3 and c₃ of symmetric powers.

  Any commutative ring:
    e3_four     4×4: e3 = sum of principal 3×3 minors
    c3_sym2     A 2×2: c₃(Sym²A) = d³
    c3_sym3     A 2×2: c₃(Sym³A) = d³(t³ − 2dt)
  Lean 4 core only, no axioms.
-/
import lib.E3Dsum

namespace LibE3Small
open DetChain LibRing LibCharQuad LibE3Rec

variable {R : Type} (K : CRing R)

theorem e3_four (M : Nat → Nat → R) : e3 K 4 M = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 3)))))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 3 3) K.zero)) (K.neg K.zero)) (K.mul (M 2 2) (K.add (K.add K.zero (K.mul (M 3 3) K.zero)) (K.neg K.zero)))) (K.neg (K.add (K.mul (M 2 3) (K.add (K.mul (M 3 2) (K.add (M 3 3) K.zero)) (K.neg (K.add (K.mul (M 3 3) (M 3 2)) K.zero)))) K.zero))) (K.mul (M 1 1) (K.add (K.add (K.add (K.add K.zero (K.mul (M 3 3) K.zero)) (K.neg K.zero)) (K.mul (M 2 2) (K.add (M 3 3) K.zero))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) K.zero))))) (K.neg (K.add (K.mul (M 1 2) (K.add (K.mul (M 2 1) (K.add (M 2 2) (K.add (M 3 3) K.zero))) (K.neg (K.add (K.mul (M 2 2) (M 2 1)) (K.add (K.mul (M 2 3) (M 3 1)) K.zero))))) (K.add (K.mul (M 1 3) (K.add (K.mul (M 3 1) (K.add (M 2 2) (K.add (M 3 3) K.zero))) (K.neg (K.add (K.mul (M 3 2) (M 2 1)) (K.add (K.mul (M 3 3) (M 3 1)) K.zero))))) K.zero)))) (K.mul (M 0 0) (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 3 3) K.zero)) (K.neg K.zero)) (K.mul (M 2 2) (K.add (M 3 3) K.zero))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) K.zero))) (K.mul (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero)))) (K.neg (K.add (K.mul (M 1 2) (M 2 1)) (K.add (K.mul (M 1 3) (M 3 1)) K.zero)))))) (K.neg (K.add (K.mul (M 0 1) (K.add (K.mul (M 1 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero)))) (K.neg (K.add (K.mul (M 1 1) (M 1 0)) (K.add (K.mul (M 1 2) (M 2 0)) (K.add (K.mul (M 1 3) (M 3 0)) K.zero)))))) (K.add (K.mul (M 0 2) (K.add (K.mul (M 2 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero)))) (K.neg (K.add (K.mul (M 2 1) (M 1 0)) (K.add (K.mul (M 2 2) (M 2 0)) (K.add (K.mul (M 2 3) (M 3 0)) K.zero)))))) (K.add (K.mul (M 0 3) (K.add (K.mul (M 3 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero)))) (K.neg (K.add (K.mul (M 3 1) (M 1 0)) (K.add (K.mul (M 3 2) (M 2 0)) (K.add (K.mul (M 3 3) (M 3 0)) K.zero)))))) K.zero))))) = _
  lib_ring

theorem c3_sym2 (A : Nat → Nat → R) : LibCharPolyC.c K 3 3 (LibSym2.s2 K A) = (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  rw [LibCharPolyC.cn, LibDet3.det_three]
  unfold LibDet3.sarrus
  dsimp only [LibSym2.s2, Nat.beq, cond]
  lib_ring

theorem c3_sym3 (A : Nat → Nat → R) : LibCharPolyC.c K 3 4 (LibSym3.s3 K A)
    = K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (A 0 0) (A 1 1)))))) := by
  rw [c3_e3, e3_four]
  dsimp only [LibSym3.s3, Nat.beq, cond]
  lib_ring

end LibE3Small

#print axioms LibE3Small.e3_four
#print axioms LibE3Small.c3_sym2
#print axioms LibE3Small.c3_sym3
