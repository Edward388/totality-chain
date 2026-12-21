/-
  lib/SymTensor.lean — T46 shared library, cycle 474 (G139, G140): A⊗A = Sym²A ⊕ det A (power sums and local factors).

  Any commutative ring, A 2×2 (t, d):
    tr_AA_pow      tr((A⊗A)^{k+1}) = tr((Sym²A)^{k+1}) + d^{k+1}
    euler_AA       det(I − x(A⊗A)) = det(I − x Sym²A) · (1 − d x)
  (Kron.ptr_kron_pow + Sym2.tr_s2_pow;  TensorEuler (B = A) and Sym2Euler compared via lib_ring.
   Local version of L(s, π × π) = L(s, Sym²π) L(s, ω).)
  Lean 4 core only, no axioms.
-/
import lib.PermConj

namespace LibSymTensor
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron

variable {R : Type} (K : CRing R)

/-- **tr((A⊗A)^{k+1}) = tr((Sym²A)^{k+1}) + d^{k+1}.** -/
theorem tr_AA_pow (A : Nat → Nat → R) (k : Nat) :
    ptr K 2 2 (ppow K 2 2 (kron K A A) (k + 1))
      = K.add (trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) (k + 1))) (pw K (det K 2 A) (k + 1)) := by
  rw [ptr_kron_pow, LibSym2.tr_s2_pow]
  generalize trace (toSemi K) 2 (mpow (toSemi K) 2 A (k + 1)) = T
  generalize pw K (det K 2 A) (k + 1) = D
  lib_ring

/-- **det(I − x(A⊗A)) = det(I − x Sym²A)(1 − dx).** -/
theorem euler_AA (A : Nat → Nat → R) (x : R) :
    det K 4 (LibTensorEuler.imk K A A x)
      = K.mul (det K 3 (LibSym2Euler.im3 K A x))
          (K.add K.one (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) x))) := by
  rw [LibTensorEuler.det_tensor_euler, LibSym2Euler.det_sym2_euler]
  generalize K.add (A 0 0) (A 1 1) = t
  generalize K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d
  lib_ring

end LibSymTensor

#print axioms LibSymTensor.tr_AA_pow
#print axioms LibSymTensor.euler_AA
