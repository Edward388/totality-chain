/-
  lib/DetMulSmall.lean — T46 shared library, cycle 302: multiplication theorem and transpose for small matrices.

  Commutative ring K, LibMat.mmul (toSemi K) n (product of size n), mm2/mm3 (product entries expanded):
    det2_mul    det 2 (A B) = det 2 A · det 2 B
    det3_mul    det 3 (A B) = det 3 A · det 3 B
    det2_trans, det3_trans   det (Aᵀ) = det A
  (From Det.det_two, Det3.det_three and lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.Det3

namespace LibDetMulSmall
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDet3

variable {R : Type} (K : CRing R)

theorem mm2 (A B : Nat → Nat → R) (i j : Nat) :
    mmul (toSemi K) 2 A B i j = K.add (K.mul (A i 0) (B 0 j)) (K.mul (A i 1) (B 1 j)) := by
  show K.add (K.mul (A i 0) (B 0 j)) (K.add (K.mul (A i 1) (B 1 j)) K.zero) = _; lib_ring

theorem mm3 (A B : Nat → Nat → R) (i j : Nat) :
    mmul (toSemi K) 3 A B i j = K.add (K.add (K.mul (A i 0) (B 0 j)) (K.mul (A i 1) (B 1 j))) (K.mul (A i 2) (B 2 j)) := by
  show K.add (K.mul (A i 0) (B 0 j)) (K.add (K.mul (A i 1) (B 1 j)) (K.add (K.mul (A i 2) (B 2 j)) K.zero)) = _; lib_ring

theorem det2_mul (A B : Nat → Nat → R) :
    det K 2 (mmul (toSemi K) 2 A B) = K.mul (det K 2 A) (det K 2 B) := by
  rw [det_two K (mmul (toSemi K) 2 A B), det_two K A, det_two K B, mm2, mm2, mm2, mm2]
  unfold det2; lib_ring

theorem det3_mul (A B : Nat → Nat → R) :
    det K 3 (mmul (toSemi K) 3 A B) = K.mul (det K 3 A) (det K 3 B) := by
  rw [det_three K (mmul (toSemi K) 3 A B), det_three K A, det_three K B]
  unfold sarrus
  rw [mm3, mm3, mm3, mm3, mm3, mm3, mm3, mm3, mm3]
  lib_ring

theorem det2_trans (A : Nat → Nat → R) : det K 2 (LibMat.trans A) = det K 2 A := by
  rw [det_two K (LibMat.trans A), det_two K A]; unfold det2 LibMat.trans; lib_ring

theorem det3_trans (A : Nat → Nat → R) : det K 3 (LibMat.trans A) = det K 3 A := by
  rw [det_three K (LibMat.trans A), det_three K A]; unfold sarrus LibMat.trans; lib_ring

end LibDetMulSmall

#print axioms LibDetMulSmall.det2_mul
#print axioms LibDetMulSmall.det3_mul
#print axioms LibDetMulSmall.det2_trans
#print axioms LibDetMulSmall.det3_trans

#print axioms LibDetMulSmall.mm2
#print axioms LibDetMulSmall.mm3
