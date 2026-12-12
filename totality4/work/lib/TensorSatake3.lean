/-
  lib/TensorSatake3.lean — T46 shared library, cycle 457 (G122): power sums of the tensor Satake companion matrix (k = 3, 4).

  Adding c₁ = −d₁d₂t₁t₂, c₀ = d₁²d₂² to the coefficients of TensorSatake2:
    q3 / q4       p₃, p₄ via Newton (n = 3, (d,e) = (1,2), (0,3))
    match34       for k = 3, 4, tr C^k = s_k(A)s_k(B) = tr((A⊗B)^k)
  (together with TensorSatake2.match12 this covers all 1 ≤ k ≤ 4 — by TensorSatake.tensor_unique, cT is the unique tensor Satake polynomial.)
  Lean 4 core only, no axioms.
-/
import lib.DsumPow

namespace LibTensorSatake3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibPowSumRec LibKron LibTensorSatake2

variable {R : Type} (K : CRing R) (c : Nat → R) (t1 d1 t2 d2 : R)

def C2 : R := K.add (K.add (K.mul d2 (K.mul t1 t1)) (K.mul d1 (K.mul t2 t2))) (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2)))

theorem q3 :
    ptr K c 3 3 = K.add (K.add (K.neg (K.mul (c 2) (ptr K c 3 1))) (K.neg (K.mul (c 3) (ptr K c 3 2))))
      (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (c 1))) := by
  have h := LibNewtonGen.newton K c 1 2
  have h' : K.add (K.add (ptr K c 3 3) (K.add (K.mul (c 2) (ptr K c 3 1)) (K.add (K.mul (c 3) (ptr K c 3 2)) K.zero)))
      (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (c 1)) = K.zero := h
  generalize ptr K c 3 3 = P at h' ⊢
  rw [show P = K.add (K.add (K.add P (K.add (K.mul (c 2) (ptr K c 3 1)) (K.add (K.mul (c 3) (ptr K c 3 2)) K.zero)))
      (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (c 1)))
      (K.neg (K.add (K.add (K.mul (c 2) (ptr K c 3 1)) (K.add (K.mul (c 3) (ptr K c 3 2)) K.zero))
      (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (c 1)))) by lib_ring, h']
  lib_ring

theorem q4 :
    ptr K c 3 4 = K.add (K.add (K.add (K.neg (K.mul (c 1) (ptr K c 3 1))) (K.neg (K.mul (c 2) (ptr K c 3 2))))
      (K.neg (K.mul (c 3) (ptr K c 3 3)))) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (c 0))) := by
  have h := LibNewtonGen.newton K c 0 3
  have h' : K.add (K.add (ptr K c 3 4) (K.add (K.mul (c 1) (ptr K c 3 1)) (K.add (K.mul (c 2) (ptr K c 3 2))
      (K.add (K.mul (c 3) (ptr K c 3 3)) K.zero))))
      (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (c 0)) = K.zero := h
  generalize ptr K c 3 4 = P at h' ⊢
  rw [show P = K.add (K.add (K.add P (K.add (K.mul (c 1) (ptr K c 3 1)) (K.add (K.mul (c 2) (ptr K c 3 2))
      (K.add (K.mul (c 3) (ptr K c 3 3)) K.zero))))
      (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (c 0)))
      (K.neg (K.add (K.add (K.mul (c 1) (ptr K c 3 1)) (K.add (K.mul (c 2) (ptr K c 3 2))
      (K.add (K.mul (c 3) (ptr K c 3 3)) K.zero)))
      (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (c 0)))) by lib_ring, h']
  lib_ring

/-- **For k = 3, 4, tr C^k = s_k(A)s_k(B)** (coefficients in t, d). -/
theorem match34 (h3 : c 3 = K.neg (K.mul t1 t2)) (h2 : c 2 = C2 K t1 d1 t2 d2)
    (h1 : c 1 = K.neg (K.mul (K.mul d1 d2) (K.mul t1 t2))) (h0 : c 0 = K.mul (K.mul d1 d1) (K.mul d2 d2)) :
    ptr K c 3 3 = K.mul (LibPsum2.s K t1 d1 3) (LibPsum2.s K t2 d2 3)
    ∧ ptr K c 3 4 = K.mul (LibPsum2.s K t1 d1 4) (LibPsum2.s K t2 d2 4) := by
  have e1 := q1 K c t1 t2 h3
  have e2 := q2 K c t1 d1 t2 d2 h3 h2
  have e3 := q3 K c
  rw [e1, e2, h3, h2, h1] at e3
  refine ⟨?_, ?_⟩
  · rw [e3]
    show _ = K.mul (K.add (K.mul t1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one))))) (K.neg (K.mul d1 t1)))
      (K.add (K.mul t2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))) (K.neg (K.mul d2 t2)))
    unfold C2; lib_ring
  · rw [q4, e1, e2, e3, h3, h2, h1, h0]
    show _ = K.mul (K.add (K.mul t1 (K.add (K.mul t1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one))))) (K.neg (K.mul d1 t1))))
        (K.neg (K.mul d1 (K.add (K.mul t1 t1) (K.neg (K.mul d1 (K.add K.one K.one)))))))
      (K.add (K.mul t2 (K.add (K.mul t2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one))))) (K.neg (K.mul d2 t2))))
        (K.neg (K.mul d2 (K.add (K.mul t2 t2) (K.neg (K.mul d2 (K.add K.one K.one)))))))
    unfold C2; lib_ring

end LibTensorSatake3

#print axioms LibTensorSatake3.q3
#print axioms LibTensorSatake3.q4
#print axioms LibTensorSatake3.match34
