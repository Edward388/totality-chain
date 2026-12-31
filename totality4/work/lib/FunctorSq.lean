/-
  lib/FunctorSq.lean — T46 shared library, cycle 597 (G321, G322): traces of squares of ∧² and Sym².

  Any commutative ring:
    ext2_sq_tr    4×4: tr(∧²M)² = c₂² − 2c₁c₃ + 2c₄              (FunctorPow.ext2_pow4 + Ext2Pow)
    sym2_sq_tr3   3×3: tr(Sym²M)² + (c₂² − 2c₁c₃) = (c₁² − 2c₂)²   (TensorSq3Psum + KronPowFlat + Ext2ThreeInv; rearranged form of tr(∧²M)²)
  Lean 4 core only, no axioms.
-/
import lib.TensorSq3Psum

namespace LibFunctorSq
open DetChain LibRing LibSum LibSemi LibMat LibDet LibKron LibKronDetGen

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem d_0 : LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) 0 0 = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) 0 0 := by
  show (K.add (K.mul ((mpow (toSemi K) 4 M 2) 0 0) ((mpow (toSemi K) 4 M 2) 1 1)) (K.neg (K.mul ((mpow (toSemi K) 4 M 2) 0 1) ((mpow (toSemi K) 4 M 2) 1 0)))) = (K.add (K.mul ((mmul (toSemi K) 4 M M) 0 0) ((mmul (toSemi K) 4 M M) 1 1)) (K.neg (K.mul ((mmul (toSemi K) 4 M M) 0 1) ((mmul (toSemi K) 4 M M) 1 0))))
  rw [LibTracePow34.mpow2 K M 4 0 0 (by decide), LibTracePow34.mpow2 K M 4 1 1 (by decide), LibTracePow34.mpow2 K M 4 0 1 (by decide), LibTracePow34.mpow2 K M 4 1 0 (by decide)]
theorem d_1 : LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) 1 1 = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) 1 1 := by
  show (K.add (K.mul ((mpow (toSemi K) 4 M 2) 0 0) ((mpow (toSemi K) 4 M 2) 2 2)) (K.neg (K.mul ((mpow (toSemi K) 4 M 2) 0 2) ((mpow (toSemi K) 4 M 2) 2 0)))) = (K.add (K.mul ((mmul (toSemi K) 4 M M) 0 0) ((mmul (toSemi K) 4 M M) 2 2)) (K.neg (K.mul ((mmul (toSemi K) 4 M M) 0 2) ((mmul (toSemi K) 4 M M) 2 0))))
  rw [LibTracePow34.mpow2 K M 4 0 0 (by decide), LibTracePow34.mpow2 K M 4 2 2 (by decide), LibTracePow34.mpow2 K M 4 0 2 (by decide), LibTracePow34.mpow2 K M 4 2 0 (by decide)]
theorem d_2 : LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) 2 2 = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) 2 2 := by
  show (K.add (K.mul ((mpow (toSemi K) 4 M 2) 0 0) ((mpow (toSemi K) 4 M 2) 3 3)) (K.neg (K.mul ((mpow (toSemi K) 4 M 2) 0 3) ((mpow (toSemi K) 4 M 2) 3 0)))) = (K.add (K.mul ((mmul (toSemi K) 4 M M) 0 0) ((mmul (toSemi K) 4 M M) 3 3)) (K.neg (K.mul ((mmul (toSemi K) 4 M M) 0 3) ((mmul (toSemi K) 4 M M) 3 0))))
  rw [LibTracePow34.mpow2 K M 4 0 0 (by decide), LibTracePow34.mpow2 K M 4 3 3 (by decide), LibTracePow34.mpow2 K M 4 0 3 (by decide), LibTracePow34.mpow2 K M 4 3 0 (by decide)]
theorem d_3 : LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) 3 3 = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) 3 3 := by
  show (K.add (K.mul ((mpow (toSemi K) 4 M 2) 1 1) ((mpow (toSemi K) 4 M 2) 2 2)) (K.neg (K.mul ((mpow (toSemi K) 4 M 2) 1 2) ((mpow (toSemi K) 4 M 2) 2 1)))) = (K.add (K.mul ((mmul (toSemi K) 4 M M) 1 1) ((mmul (toSemi K) 4 M M) 2 2)) (K.neg (K.mul ((mmul (toSemi K) 4 M M) 1 2) ((mmul (toSemi K) 4 M M) 2 1))))
  rw [LibTracePow34.mpow2 K M 4 1 1 (by decide), LibTracePow34.mpow2 K M 4 2 2 (by decide), LibTracePow34.mpow2 K M 4 1 2 (by decide), LibTracePow34.mpow2 K M 4 2 1 (by decide)]
theorem d_4 : LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) 4 4 = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) 4 4 := by
  show (K.add (K.mul ((mpow (toSemi K) 4 M 2) 1 1) ((mpow (toSemi K) 4 M 2) 3 3)) (K.neg (K.mul ((mpow (toSemi K) 4 M 2) 1 3) ((mpow (toSemi K) 4 M 2) 3 1)))) = (K.add (K.mul ((mmul (toSemi K) 4 M M) 1 1) ((mmul (toSemi K) 4 M M) 3 3)) (K.neg (K.mul ((mmul (toSemi K) 4 M M) 1 3) ((mmul (toSemi K) 4 M M) 3 1))))
  rw [LibTracePow34.mpow2 K M 4 1 1 (by decide), LibTracePow34.mpow2 K M 4 3 3 (by decide), LibTracePow34.mpow2 K M 4 1 3 (by decide), LibTracePow34.mpow2 K M 4 3 1 (by decide)]
theorem d_5 : LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) 5 5 = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) 5 5 := by
  show (K.add (K.mul ((mpow (toSemi K) 4 M 2) 2 2) ((mpow (toSemi K) 4 M 2) 3 3)) (K.neg (K.mul ((mpow (toSemi K) 4 M 2) 2 3) ((mpow (toSemi K) 4 M 2) 3 2)))) = (K.add (K.mul ((mmul (toSemi K) 4 M M) 2 2) ((mmul (toSemi K) 4 M M) 3 3)) (K.neg (K.mul ((mmul (toSemi K) 4 M M) 2 3) ((mmul (toSemi K) 4 M M) 3 2))))
  rw [LibTracePow34.mpow2 K M 4 2 2 (by decide), LibTracePow34.mpow2 K M 4 3 3 (by decide), LibTracePow34.mpow2 K M 4 2 3 (by decide), LibTracePow34.mpow2 K M 4 3 2 (by decide)]

theorem diag_eq (i : Nat) (hi : i < 6) :
    LibExt2Four.ext2 K (mpow (toSemi K) 4 M 2) i i = LibExt2Four.ext2 K (mmul (toSemi K) 4 M M) i i := by
  rcases LibCGGen2.six i hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d_0 K M
  · exact d_1 K M
  · exact d_2 K M
  · exact d_3 K M
  · exact d_4 K M
  · exact d_5 K M

/-- **tr(∧²M)² = tr ∧²(MM)** (4×4; value is Ext2Pow.tr_ext2_sq: c₂² − 2c₁c₃ + 2c₄). -/
theorem ext2_sq_tr : trace (toSemi K) 6 (mpow (toSemi K) 6 (LibExt2Four.ext2 K M) 2)
    = trace (toSemi K) 6 (LibExt2Four.ext2 K (mmul (toSemi K) 4 M M)) := by
  rw [LibTracePow34.trace_congr K 6 _ _ (fun i hi => (LibFunctorPow.ext2_pow4 K M 2 i i hi hi).symm)]
  exact LibTracePow34.trace_congr K 6 _ _ (fun i hi => diag_eq K M i hi)

/-- **tr(Sym²M)² + (c₂² − 2c₁c₃) = (c₁² − 2c₂)²** (3×3). -/
theorem sym2_sq_tr3 :
    K.add (trace (toSemi K) 6 (mpow (toSemi K) 6 (LibSym2Three.sym2 K M) 2)) (K.add (K.mul (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2)))))))))
      = K.mul (K.add (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (M 0 0) (M 1 1)) (M 2 2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))))) (K.add (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (M 0 0) (M 1 1)) (M 2 2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))))) := by
  have h := LibTensorSq3Psum.tensor_sq3_psum K M 2
  have hk : trace (toSemi K) (3 + 6) (mpow (toSemi K) (3 + 6) (LibTensorSq3.MM K M) 2)
      = K.mul (trace (toSemi K) 3 (mpow (toSemi K) 3 M 2)) (trace (toSemi K) 3 (mpow (toSemi K) 3 M 2)) :=
    LibKronPowFlat.tr_fl_pow K 2 2 M M 2
  have he : trace (toSemi K) 3 (mpow (toSemi K) 3 (LibExt2Three.ext2 K M) 2) = K.add (K.mul (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2)))))))) :=
    (LibTracePow34.trace_congr K 3 _ _ (fun i hi => LibTracePow34.mpow2 K (LibExt2Three.ext2 K M) 3 i i hi)).trans (LibExt2ThreeInv.tr_ext2_sq K M)
  rw [hk, he, LibTracePow34.tr_sq3] at h
  generalize trace (toSemi K) 6 (mpow (toSemi K) 6 (LibSym2Three.sym2 K M) 2) = S at h ⊢
  rw [h]
  generalize (K.add (K.mul (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (LibDet3.sarrus K M))))) = Y
  lib_ring

end LibFunctorSq

#print axioms LibFunctorSq.ext2_sq_tr
#print axioms LibFunctorSq.sym2_sq_tr3

#print axioms LibFunctorSq.d_0
#print axioms LibFunctorSq.d_1
#print axioms LibFunctorSq.d_2
#print axioms LibFunctorSq.d_3
#print axioms LibFunctorSq.d_4
#print axioms LibFunctorSq.d_5
#print axioms LibFunctorSq.diag_eq
