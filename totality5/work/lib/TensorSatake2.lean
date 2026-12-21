/-
  lib/TensorSatake2.lean — T46 shared library, cycle 455 (G117): power sums of the tensor Satake companion matrix (k = 1, 2).

  Any commutative ring, A, B 2×2 (t₁, d₁ / t₂, d₂), 4×4 companion matrix coefficients (TensorLocal.cT / inverse of TensorEuler):
    c₃ = −t₁t₂,  c₂ = d₂t₁² + d₁t₂² − 2d₁d₂,  c₁ = −d₁d₂t₁t₂,  c₀ = d₁²d₂²
    q1 / q2      p₁ = t₁t₂,  p₂ = t₁²t₂² − 2c₂     (NewtonGen, n = 3)
    match12      for k = 1, 2: tr C^k = tr((A⊗B)^k) = s_k(A)s_k(B)     (Satake2.tensor_psum)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Satake

namespace LibTensorSatake2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibPowSumRec LibKron

variable {R : Type} (K : CRing R) (c : Nat → R) (t1 d1 t2 d2 : R)
  (h3 : c 3 = K.neg (K.mul t1 t2))
  (h2 : c 2 = K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2))))

include h3 in
theorem q1 : ptr K c 3 1 = K.mul t1 t2 := by
  have h := LibNewtonGen.newton K c 3 0
  have h' : K.add (K.add (ptr K c 3 1) K.zero) (K.mul (K.add K.one K.zero) (c 3)) = K.zero := h
  rw [h3] at h'
  rw [show ptr K c 3 1 = K.add (K.add (K.add (ptr K c 3 1) K.zero) (K.mul (K.add K.one K.zero) (K.neg (K.mul t1 t2)))) (K.mul t1 t2) by
    lib_ring, h']
  lib_ring

include h3 h2 in
theorem q2 : ptr K c 3 2
    = K.add (K.mul (K.mul t1 t2) (K.mul t1 t2))
        (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2)))))) := by
  have h := LibNewtonGen.newton K c 2 1
  have h' : K.add (K.add (ptr K c 3 2) (K.add (K.mul (c 3) (ptr K c 3 1)) K.zero)) (K.mul (K.add K.one (K.add K.one K.zero)) (c 2)) = K.zero := h
  rw [q1 K c t1 t2 h3, h3, h2] at h'
  generalize ptr K c 3 2 = P at h' ⊢
  generalize K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2))) = C2 at h' ⊢
  rw [show P = K.add (K.add (K.add P (K.add (K.mul (K.neg (K.mul t1 t2)) (K.mul t1 t2)) K.zero)) (K.mul (K.add K.one (K.add K.one K.zero)) C2))
      (K.neg (K.add (K.add (K.mul (K.neg (K.mul t1 t2)) (K.mul t1 t2)) K.zero) (K.mul (K.add K.one (K.add K.one K.zero)) C2))) by lib_ring, h']
  lib_ring

/-- **For k = 1, 2: tr C^k = tr((A⊗B)^k).** -/
theorem match12 (A B : Nat → Nat → R) (c : Nat → R)
    (h3 : c 3 = K.neg (K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1))))
    (h2 : c 2 = K.add (K.add (K.mul (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))
        (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))))
      (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.add (B 0 0) (B 1 1)) (K.add (B 0 0) (B 1 1)))))
      (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
        (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))))))
    (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ptr K c 3 k = LibKron.ptr K 2 2 (ppow K 2 2 (kron K A B) k) := by
  rw [LibSatake2.tensor_psum]
  generalize K.add (A 0 0) (A 1 1) = t1 at h3 h2 ⊢
  generalize K.add (B 0 0) (B 1 1) = t2 at h3 h2 ⊢
  generalize K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d1 at h2 ⊢
  generalize K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))) = d2 at h2 ⊢
  cases k with
  | zero => exact absurd hk1 (Nat.not_succ_le_zero 0)
  | succ k' =>
    cases k' with
    | zero => rw [q1 K c t1 t2 h3]; rfl
    | succ k'' =>
      cases k'' with
      | zero =>
        rw [q2 K c t1 d1 t2 d2 h3 h2]
        show _ = K.mul (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one)))) (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))
        lib_ring
      | succ k3 => exact absurd hk2 (fun h => Nat.not_succ_le_zero k3 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

end LibTensorSatake2

#print axioms LibTensorSatake2.q1
#print axioms LibTensorSatake2.q2
#print axioms LibTensorSatake2.match12
