/-
  lib/Sym3Satake.lean — T46 shared library, cycle 476 (G137): power sums of the symmetric-cube Satake companion matrix.

  Any commutative ring, A 2×2 (t, d), 4×4 companion matrix coefficients c₃ = −e₁, c₂ = e₂, c₁ = −e₃, c₀ = e₄ (Sym3Euler):
    pg1 … pg4      general form of Newton (n = 3): p₁ = −c₃, p₂ = −c₃p₁ − 2c₂, p₃ = −c₂p₁ − c₃p₂ − 3c₁, p₄ = −c₁p₁ − c₂p₂ − c₃p₃ − 4c₀
    match_k        for 1 ≤ k ≤ 4, tr C^k = tr (Sym³A)^k  (= s_k³ − 2 s_k d^k)
  (same form as TensorSatake: the polynomial of Sym3Euler is the Satake polynomial of Sym³A.)
  Lean 4 core only, no axioms.
-/
import lib.SymTraceU

namespace LibSym3Satake
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPowSumRec

variable {R : Type} (K : CRing R) (c : Nat → R)

theorem pg1 : ptr K c 3 1 = K.neg (c 3) := by
  have h : K.add (K.add (ptr K c 3 1) K.zero) (K.mul (K.add K.one K.zero) (c 3)) = K.zero := LibNewtonGen.newton K c 3 0
  generalize ptr K c 3 1 = P at h ⊢
  rw [show P = K.add (K.add (K.add P K.zero) (K.mul (K.add K.one K.zero) (c 3))) (K.neg (c 3)) by lib_ring, h]; lib_ring

theorem pg2 : ptr K c 3 2 = K.add (K.neg (K.mul (c 3) (ptr K c 3 1))) (K.neg (K.mul (K.add K.one K.one) (c 2))) := by
  have h : K.add (K.add (ptr K c 3 2) (K.add (K.mul (c 3) (ptr K c 3 1)) K.zero)) (K.mul (K.add K.one (K.add K.one K.zero)) (c 2)) = K.zero :=
    LibNewtonGen.newton K c 2 1
  generalize ptr K c 3 2 = P at h ⊢
  rw [show P = K.add (K.add (K.add P (K.add (K.mul (c 3) (ptr K c 3 1)) K.zero)) (K.mul (K.add K.one (K.add K.one K.zero)) (c 2)))
      (K.neg (K.add (K.add (K.mul (c 3) (ptr K c 3 1)) K.zero) (K.mul (K.add K.one (K.add K.one K.zero)) (c 2)))) by lib_ring, h]
  lib_ring

/-- **For 1 ≤ k ≤ 4, tr C^k = tr(Sym³A)^k.** -/
theorem match_k (A : Nat → Nat → R) (t d : R) (ht : K.add (A 0 0) (A 1 1) = t)
    (hd : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = d)
    (h3 : c 3 = K.neg (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d))))) (h2 : c 2 = (K.add (K.add (K.mul d (K.mul (K.mul t t) (K.mul t t))) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul t t) (K.mul d d))))) (K.mul (K.add K.one K.one) (K.mul (K.mul d d) d)))) (h1 : c 1 = K.neg (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d)))))) (h0 : c 0 = (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul d d) d)))
    (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ptr K c 3 k = trace (toSemi K) 4 (mpow (toSemi K) 4 (LibSym3.s3 K A) k) := by
  have q1 := pg1 K c
  have q2 := pg2 K c
  have q3 := LibTensorSatake3.q3 K c
  have q4 := LibTensorSatake3.q4 K c
  have hdet : det K 2 A = d := by rw [det_two]; exact hd
  cases k with
  | zero => exact absurd hk1 (Nat.not_succ_le_zero 0)
  | succ k' =>
    rw [LibSym3Mul.tr_s3_pow K A k']
    have hT : K.add (mpow (toSemi K) 2 A (k' + 1) 0 0) (mpow (toSemi K) 2 A (k' + 1) 1 1) = LibPsum2.s K t d (k' + 1) := by
      have tr := LibTrace2.tr_pow K A (k' + 1)
      rw [ht, hd] at tr
      rw [← tr]
      show _ = K.add (mpow (toSemi K) 2 A (k' + 1) 0 0) (K.add (mpow (toSemi K) 2 A (k' + 1) 1 1) K.zero); lib_ring
    rw [hT, hdet]
    rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 from LibSym3Mul.four k' (Nat.lt_of_succ_le hk4)) with rfl | rfl | rfl | rfl
    · rw [q1, h3]; show _ = K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t (K.mul K.one d)))); lib_ring
    · rw [q2, q1, h3, h2]; show _ = K.add (K.mul (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.mul (K.mul K.one d) d)))); lib_ring
    · rw [q3, q2, q1, h3, h2, h1]; show _ = K.add (K.mul (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.mul (K.mul (K.mul K.one d) d) d)))); lib_ring
    · rw [q4, q3, q2, q1, h3, h2, h1, h0]; show _ = K.add (K.mul (K.mul (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))))) (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))))))) (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))))) (K.mul (K.mul (K.mul (K.mul K.one d) d) d) d)))); lib_ring

end LibSym3Satake

#print axioms LibSym3Satake.pg1
#print axioms LibSym3Satake.pg2
#print axioms LibSym3Satake.match_k
