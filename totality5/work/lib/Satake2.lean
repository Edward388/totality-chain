/-
  lib/Satake2.lean — T46 shared library, cycle 447 (G115, G114): power sums of tensor and symmetric square of 2×2 Satake data.

    tensor_psum   any 2×2 A, B:  tr((A⊗B)^k) = s_k(tr A, det A) · s_k(tr B, det B)          (G115)
    sym2_roots    field, α ≠ β roots of x² − tx + d, A = comp (c₁ = −t, c₀ = d):
                  tr (Sym²A)^{k+1} = α^{2(k+1)} + (αβ)^{k+1} + β^{2(k+1)}                     (G114)
  (Kron.ptr_kron_pow + Trace2.tr_pow;  Sym2.tr_s2_pow + Psum2.tr_pow2 + Psum2Roots.s_roots + Companion.det_comp.
   local data for agent1 lang/TensorLocal (GL2 × GL2 → GL4) and the symmetric square lift.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Det

namespace LibSatake2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibKron

variable {R : Type} (K : CRing R)

/-- **tr((A⊗B)^k) = s_k(A) s_k(B).** -/
theorem tensor_psum (A B : Nat → Nat → R) (k : Nat) :
    ptr K 2 2 (ppow K 2 2 (kron K A B) k)
      = K.mul (LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k)
          (LibPsum2.s K (K.add (B 0 0) (B 1 1)) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) k) := by
  rw [ptr_kron_pow, LibTrace2.tr_pow, LibTrace2.tr_pow]

/-- **tr (Sym²A)^{k+1} = α^{2(k+1)} + (αβ)^{k+1} + β^{2(k+1)}.** -/
theorem sym2_roots (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (t d α β : R) (hab : α ≠ β)
    (ha : K.add (K.add (K.mul α α) (K.neg (K.mul t α))) d = K.zero)
    (hb : K.add (K.add (K.mul β β) (K.neg (K.mul t β))) d = K.zero) (hd : d = K.mul α β)
    (c : Nat → R) (h1 : c 1 = K.neg t) (h0 : c 0 = d) (k : Nat) :
    trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K (comp K c 1)) (k + 1))
      = K.add (K.add (pw K (K.mul α α) (k + 1)) (pw K (K.mul α β) (k + 1))) (pw K (K.mul β β) (k + 1)) := by
  rw [LibSym2.tr_s2_pow, LibPsum2.tr_pow2 K c t d h1 h0 (k + 1),
    LibPsum2Roots.s_roots K hK h10 hinv t d α β hab ha hb (k + 1), LibCompanion.det_comp K c 1, h0, hd]
  rw [show K.mul (sg K 1) (K.neg (K.mul α β)) = K.mul α β by
    show K.mul (K.mul K.one (K.neg K.one)) (K.neg (K.mul α β)) = K.mul α β; lib_ring]
  rw [LibCentralBinom2.pw_mul K α α, LibCentralBinom2.pw_mul K α β, LibCentralBinom2.pw_mul K β β]
  generalize pw K α (k + 1) = P
  generalize pw K β (k + 1) = Q
  lib_ring

end LibSatake2

#print axioms LibSatake2.tensor_psum
#print axioms LibSatake2.sym2_roots
