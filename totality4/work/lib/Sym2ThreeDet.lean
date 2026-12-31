/-
  lib/Sym2ThreeDet.lean — T46 shared library, cycle 593 (G316): determinant relation for 3×3 Sym².

  Any commutative ring, M any 3×3, d = det M:
    det_tensor_sq3   det(M⊗M) = det(∧²M) · det(Sym²M)          (P, Q of TensorSq3: det_conj_gen + DetBlock)
    sym2_det_rel     d² · det Sym²M = d³ · d³                    (det ∧²M = d² (Ext2ThreeInv), det(M⊗M) = d³d³ (KronDetGen))
  (If d is not a zero divisor, det Sym²M = d⁴.)
  Lean 4 core only, no axioms.
-/
import lib.TensorSq3

namespace LibSym2ThreeDet
open DetChain LibRing LibSum LibSemi LibMat LibDet LibKron LibKronDetGen LibTensorSq3

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem det_tensor_sq3 :
    det K (3 * 3) (fl 3 (kron K M M)) = K.mul (det K 3 (LibExt2Three.ext2 K M)) (det K 6 (LibSym2Three.sym2 K M)) := by
  show det K (3 + 6) (MM K M) = _
  rw [← LibDiagLocalGen.det_conj_gen K (3 + 6) (MM K M) (Pt K) (Qt K) (pq K)]
  refine Eq.trans (LibDetBlock.det_block K 6 3 _ (fun i j hi hi' hj => by
    obtain ⟨s, rfl⟩ := LibNatSub.le_ex hi
    exact low K M s j (Nat.lt_of_add_lt_add_left hi') hj)) ?_
  have e1 := det_ext K 3 _ _ (fun i j hi hj => hx K M i j hi hj)
  have e2 := det_ext K 6 _ _ (fun i j hi hj => hy K M i j hi hj)
  rw [e1, e2]

theorem det_ext2' : det K 3 (LibExt2Three.ext2 K M) = K.mul (det K 3 M) (det K 3 M) := by
  rw [LibExt2ThreeInv.det_ext2, LibDet3.det_three]; rfl

/-- **d² · det Sym²M = d³ · d³.** -/
theorem sym2_det_rel :
    K.mul (K.mul (det K 3 M) (det K 3 M)) (det K 6 (LibSym2Three.sym2 K M)) = K.mul (pw K (det K 3 M) 3) (pw K (det K 3 M) 3) := by
  have h := (det_tensor_sq3 K M).symm.trans (det_kron K M M 2 2)
  rw [det_ext2'] at h
  exact h

end LibSym2ThreeDet

#print axioms LibSym2ThreeDet.det_tensor_sq3
#print axioms LibSym2ThreeDet.sym2_det_rel

#print axioms LibSym2ThreeDet.det_ext2'
