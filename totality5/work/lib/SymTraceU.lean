/-
  lib/SymTraceU.lean — T46 shared library, cycle 475 (G141): trace of symmetric powers = u_k.

  Any commutative ring, A 2×2 (t, d), u_k = (Pow2.uw t d k).1 (u_{k+1} = t u_k − d u_{k−1}):
    tr_sym1 / tr_sym2 / tr_sym3    tr A = u_1,  tr Sym²A = u_2,  tr Sym³A = u_3
  (Satake: tr Sym^k = h_k(α, β) = u_k — matrix version of the Hecke eigenvalue a_{p^k}; Sym2.tr_s2, Sym3.tr_s3.)
  Lean 4 core only, no axioms.
-/
import lib.SymTensor

namespace LibSymTraceU
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPow2

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem tr_sym1 : trace (toSemi K) 2 A
    = (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 1).1 := by
  show K.add (A 0 0) (K.add (A 1 1) K.zero) = K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul _ K.zero))
  lib_ring

theorem tr_sym2 : trace (toSemi K) 3 (LibSym2.s2 K A)
    = (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2).1 := by
  rw [LibSym2.tr_s2, det_two]
  show _ = K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))))
    (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one))
  unfold det2; lib_ring

theorem tr_sym3 : trace (toSemi K) 4 (LibSym3.s3 K A)
    = (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3).1 := by
  rw [LibSym3.tr_s3]
  generalize K.add (A 0 0) (A 1 1) = t
  generalize K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d
  show _ = K.add (K.mul t (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))))
    (K.neg (K.mul d (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))))
  lib_ring

end LibSymTraceU

#print axioms LibSymTraceU.tr_sym1
#print axioms LibSymTraceU.tr_sym2
#print axioms LibSymTraceU.tr_sym3
