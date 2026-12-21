/-
  lib/TensorNewton.lean — T46 shared library, cycle 504 (G167): Newton's identities for the tensor local factor.

  Any commutative ring, A, B 2×2 (t₁, d₁ / t₂, d₂), p_k = tr(fl(A⊗B))^k = s_k(A)s_k(B) (genuine 4×4 matrix powers),
  c_k = x^k coefficient of det(I − x(A⊗B)) (TensorEuler: c₁ = −t₁t₂, c₂ = d₂t₁² + d₁t₂² − 2d₁d₂, c₃ = −d₁d₂t₁t₂, c₄ = d₁²d₂²):
    newton1 … newton4   p_k + Σ_{i<k} c_{k−i} p_i + k c_k = 0     (k = 1, 2, 3, 4)
    p_is_trace          p_k = tr(fl(A⊗B))^k                       (KronPowFlat + Trace2)
  (Coefficient version of −x d/dx log det(I − xM) = Σ p_k x^k.)
  Lean 4 core only, no axioms.
-/
import lib.HeckeDiag

namespace LibTensorNewton
open DetChain LibRing LibPsum2

variable {R : Type} (K : CRing R) (t1 d1 t2 d2 : R)

theorem newton1 : (K.add (K.mul t1 t2) (K.mul K.one (K.neg (K.mul t1 t2)))) = K.zero := by
  lib_ring

theorem newton2 : (K.add (K.mul (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one)))) (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))) (K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2))))) (K.mul (K.neg (K.mul t1 t2)) (K.mul t1 t2)))) = K.zero := by
  lib_ring

theorem newton3 : (K.add (K.mul (K.add (K.mul t1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one))))) (K.neg (K.mul d1 t1))) (K.add (K.mul t2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))) (K.neg (K.mul d2 t2)))) (K.add (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.neg (K.mul (K.mul d1 d2) (K.mul t1 t2)))) (K.mul (K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2)))) (K.mul t1 t2))) (K.mul (K.neg (K.mul t1 t2)) (K.mul (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one)))) (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one)))))))) = K.zero := by
  lib_ring

theorem newton4 : (K.add (K.mul (K.add (K.mul t1 (K.add (K.mul t1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one))))) (K.neg (K.mul d1 t1)))) (K.neg (K.mul d1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one))))))) (K.add (K.mul t2 (K.add (K.mul t2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))) (K.neg (K.mul d2 t2)))) (K.neg (K.mul d2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one)))))))) (K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul d1 d1) (K.mul d2 d2))) (K.mul (K.neg (K.mul (K.mul d1 d2) (K.mul t1 t2))) (K.mul t1 t2))) (K.mul (K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2)))) (K.mul (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one)))) (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))))) (K.mul (K.neg (K.mul t1 t2)) (K.mul (K.add (K.mul t1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one))))) (K.neg (K.mul d1 t1))) (K.add (K.mul t2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))) (K.neg (K.mul d2 t2))))))) = K.zero := by
  lib_ring

/-- p_k is the trace of a genuine 4×4 matrix power. -/
theorem p_is_trace (A B : Nat → Nat → R) (k : Nat) :
    LibMat.trace (LibSum.toSemi K) ((1 + 1) * (1 + 1)) (LibMat.mpow (LibSum.toSemi K) ((1 + 1) * (1 + 1)) (LibKronDetGen.fl (1 + 1) (LibKron.kron K A B)) k)
      = K.mul (s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k)
          (s K (K.add (B 0 0) (B 1 1)) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) k) := by
  rw [LibKronPowFlat.tr_fl_pow K 1 1 A B k, LibTrace2.tr_pow, LibTrace2.tr_pow]

end LibTensorNewton

#print axioms LibTensorNewton.newton1
#print axioms LibTensorNewton.newton2
#print axioms LibTensorNewton.newton3
#print axioms LibTensorNewton.newton4
#print axioms LibTensorNewton.p_is_trace
