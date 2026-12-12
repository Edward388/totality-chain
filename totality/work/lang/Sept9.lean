/-
  lang/Sept9 — T49, cycle 779 (ℓ = 7, step 9): **the septic residue criterion through the two Jacobi sums J = J(χ, χ), J' = J(χ, χ²)
  in ℤ[ζ₇]** (Quint12 pattern): for every prime q ≠ 7, p with q⁶ = 7M + 1,
    sept_J_all    ψ(q⁻⁶) = (ph7(J² · (σ₂J')² · σ₃J) · p)^M     in 𝔽_q[ζ₇]
  (Sept5.sept_recip_all with Sept8.sept_A').
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Sept5
import lang.Sept8

namespace Sept9

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

variable (n k : Nat)

/-- **every prime q ≠ 7, p** (q⁶ = 7M + 1): ψ(q⁻⁶) = (ph7(J² (σ₂J')² σ₃J) p)^M in 𝔽_q[ζ₇]. -/
theorem sept_J_all (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hQ : (nsm (ring (2 * (7 * n + 6) + 1 + 1)) ((k + 1 + 1) ^ 6) (ring (2 * (7 * n + 6) + 1 + 1)).one) ≠ (ring (2 * (7 * n + 6) + 1 + 1)).zero) (M : Nat) (hM : ((k + 1 + 1) ^ 6) = 7 * M + 1) :
    (Sept4.psi n (ring (k + 1)) w) (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) ((k + 1 + 1) ^ 6) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1)) = pw (Cyclo7.cyc7 (ring (k + 1))) ((Cyclo7.cyc7 (ring (k + 1))).mul (Sept4.ph7 (ring (k + 1)) ((Cyclo7.cyc7 LibInt.intR).mul ((Cyclo7.cyc7 LibInt.intR).mul ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (Sept2.chi7 n w)) (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (Sept2.chi7 n w))) ((Cyclo7.cyc7 LibInt.intR).mul (Sept8.sig2 (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2))) (Sept8.sig2 (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2))))) (Sept8.sig3 (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (Sept2.chi7 n w))))) (CharSumGen.Pp (Cyclo7.cyc7 (ring (k + 1))) (2 * (7 * n + 6)))) M := by
  rw [Sept5.sept_recip_all n k hpr w hw1 hw7 hq hQ M hM, Sept8.sept_A' n (ring (k + 1)) hpr w hw1 hw7]

end Sept9

#print axioms Sept9.sept_J_all
