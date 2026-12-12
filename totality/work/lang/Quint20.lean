/-
  lang/Quint20 — T49, cycle 768 (ℓ = 5 symbol project, step 20): **the primary element A = J²σ₂(J) has A·conj(A) = p³**.
    conj_sig2      conj ∘ σ₂ = σ₂ ∘ conj on ℤ[ζ₅] (both are ζ ↦ ζ^(−2) = ζ³)
    sig2_scalar    σ₂ fixes ℤ
    normA          A · conj(A) = (J conj J)² · σ₂(J conj J) = p² · p = p³        (Quint5.quint_norm)
  With Quint18 (A ≡ −1 mod 5): A is a primary element of ℤ[ζ₅] of absolute norm squared p³, the Stickelberger element of χ.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Quint19

namespace Quint20

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

theorem conj_sig2 : ∀ z : Int × Int × Int × Int, Quint5.conj5 (Quint11.sig2 z) = Quint11.sig2 (Quint5.conj5 z)
  | (a0, a1, a2, a3) => by
    apply Prod.ext
    · show ((a0 + (-a2)) + (-(a3 + (-a2)))) = ((a0 + (-a1)) + (-(a3 + (-a1))))
      lib_int
    apply Prod.ext
    · show (-(a3 + (-a2))) = ((a2 + (-a1)) + (-(a3 + (-a1))))
      lib_int
    apply Prod.ext
    · show ((-a2) + (-(a3 + (-a2)))) = ((-a1) + (-(a3 + (-a1))))
      lib_int
    · show ((a1 + (-a2)) + (-(a3 + (-a2)))) = (-(a3 + (-a1)))
      lib_int

theorem sig2_scalar (m : Int) : Quint11.sig2 (m, 0, 0, 0) = (m, 0, 0, 0) := by
  apply Prod.ext
  · show m + -0 = m; lib_int
  apply Prod.ext
  · show (0 : Int) + -0 = 0; lib_int
  apply Prod.ext
  · show (0 : Int) + -0 = 0; lib_int
  · show -(0 : Int) = 0; lib_int

variable (n : Nat)

/-- **A · conj(A) = p³**, A = J² σ₂(J). -/
theorem normA (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint5.conj5 ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul ((Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1)), 0, 0, 0) ((Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1)), 0, 0, 0)) ((Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1)), 0, 0, 0) := by
  have hN : (Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) = ((Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1)), 0, 0, 0) := Quint5.quint_norm n hpr w hw1 hw5
  rw [Quint5.conj5_mul, Quint5.conj5_mul, conj_sig2]
  rw [show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint11.sig2 (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))))
      = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) ((Cyclo5.cyc5 LibInt.intR).mul (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) by lib_ring,
    ← Quint11.sig2_mul, hN, sig2_scalar]

end Quint20

#print axioms Quint20.conj_sig2
#print axioms Quint20.sig2_scalar
#print axioms Quint20.normA
