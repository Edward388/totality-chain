/-
  lang/Quint12 — T49, cycle 760 (ℓ = 5 symbol project, step 12): **the quintic residue criteria through the single Jacobi sum
  J = J(χ, χ) ∈ ℤ[ζ₅]** (N(J) = J·conj(J) = p, Quint5), reduced to 𝔽_q[ζ₅] by ph5 (Quint6), Pp = p·1:
    quint_J_inert   q = 5m + 4:        ψ(q)    = ph5(J² σ₂J)^(m+1) · Pp^m
    quint_J_split   q = 5(m + 1) + 1:  ψ(q⁻¹)  = (ph5(J² σ₂J) · Pp)^(m+1)
    quint_J_all     q⁴ = 5M + 1:       ψ(q⁻⁴)  = (ph5(J² σ₂J) · Pp)^M
  (Quint7, Quint8, Quint9 with Quint11.quint_A'.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Quint11

namespace Quint12

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

variable (n m k : Nat)

/-- **q ≡ 4 (mod 5)**: ψ(q) = ph5(J² σ₂J)^(m+1) p^m in 𝔽_q[ζ₅]. -/
theorem quint_J_inert (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) :
    (Quint6.psi n (ring (5 * m + 2 + 1)) w) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (Quint6.ph5 (ring (5 * m + 2 + 1)) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (m + 1)) (pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (CharSumGen.Pp (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (2 * (5 * n + 4))) m) := by
  rw [Quint7.quint_recip_inert n m hpr w hw1 hw5 hq hQ , Quint11.quint_A' n (ring (5 * m + 2 + 1)) hpr w hw1 hw5]

/-- **q ≡ 1 (mod 5)**: ψ(q⁻¹) = (ph5(J² σ₂J) p)^(m+1) in 𝔽_q[ζ₅]. -/
theorem quint_J_split (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 4 + 1 + 1) → d = 1 ∨ d = 5 * m + 4 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 4 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) :
    (Quint6.psi n (ring (5 * m + 4 + 1)) w) (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 4 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) = pw (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) ((Cyclo5.cyc5 (ring (5 * m + 4 + 1))).mul (Quint6.ph5 (ring (5 * m + 4 + 1)) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (CharSumGen.Pp (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (2 * (5 * n + 4)))) (m + 1) := by
  rw [Quint8.quint_recip_split n m hpr w hw1 hw5 hq hQ , Quint11.quint_A' n (ring (5 * m + 4 + 1)) hpr w hw1 hw5]

/-- **every prime q ≠ 5, p** (q⁴ = 5M + 1): ψ(q⁻⁴) = (ph5(J² σ₂J) p)^M in 𝔽_q[ζ₅]. -/
theorem quint_J_all (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) ((k + 1 + 1) ^ 4) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) (M : Nat) (hM : (k + 1 + 1) ^ 4 = 5 * M + 1) :
    (Quint6.psi n (ring (k + 1)) w) (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) ((k + 1 + 1) ^ 4) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) = pw (Cyclo5.cyc5 (ring (k + 1))) ((Cyclo5.cyc5 (ring (k + 1))).mul (Quint6.ph5 (ring (k + 1)) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (CharSumGen.Pp (Cyclo5.cyc5 (ring (k + 1))) (2 * (5 * n + 4)))) M := by
  rw [Quint9.quint_recip_all n k hpr w hw1 hw5 hq hQ M hM , Quint11.quint_A' n (ring (k + 1)) hpr w hw1 hw5]

end Quint12

#print axioms Quint12.quint_J_inert
#print axioms Quint12.quint_J_split
#print axioms Quint12.quint_J_all
