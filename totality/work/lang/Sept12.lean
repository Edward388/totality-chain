/-
  lang/Sept12 — T49, cycle 782 (ℓ = 7, step 12): **J' = J(χ, χ²) is fixed by σ₂**, so J' lies in the quadratic subfield ℚ(√−7)
  of ℚ(ζ₇) (the fixed field of ⟨σ₂⟩ = {1, σ₂, σ₄}), and A = ph7(J² · J'² · σ₃J).
    add1, castN_int, castZ_int, ph7_int    castZ on ℤ is the identity, so ph7 over ℤ is the identity (Sept4.ph7 LibInt.intR z = z)
    sig2_JY                                σ₂ J(χ, χ²) = J(χ², χ⁴) = J(χ², χ) = J(χ, χ²)
                                           (Sept8.sig2_J; Sept7.J_2_1 at T = ℤ via Sept8.JJ and ph7_int; Quint10.j2_swap)
    sept_A''                               A = ∏_(i≤5) J(ψ^i, ψ) = ph7(J² · J'² · σ₃J)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Sept8

namespace Sept12

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius
open LibRing (castZ castN)

theorem add1 : ∀ k : Nat, 1 + k = k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (add1 k)

theorem castN_int : ∀ k : Nat, castN LibInt.intR k = Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    show Int.add 1 (castN LibInt.intR k) = Int.ofNat (k + 1)
    rw [castN_int k]
    show Int.ofNat (1 + k) = Int.ofNat (k + 1)
    rw [add1 k]

theorem castZ_int : ∀ z : Int, castZ LibInt.intR z = z
  | .ofNat k => castN_int k
  | .negSucc k => by
    show Int.neg (castN LibInt.intR (k + 1)) = Int.negSucc k
    rw [castN_int (k + 1)]
    rfl

theorem ph7_int : ∀ z : Int × Int × Int × Int × Int × Int, Sept4.ph7 LibInt.intR z = z
  | (a0, a1, a2, a3, a4, a5) => by
    show (castZ LibInt.intR a0, castZ LibInt.intR a1, castZ LibInt.intR a2, castZ LibInt.intR a3, castZ LibInt.intR a4, castZ LibInt.intR a5) = (a0, a1, a2, a3, a4, a5)
    rw [castZ_int a0, castZ_int a1, castZ_int a2, castZ_int a3, castZ_int a4, castZ_int a5]

variable (n : Nat)

/-- **σ₂ J(χ, χ²) = J(χ, χ²)**. -/
theorem sig2_JY (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : Sept8.sig2 (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2)) = (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2)) := by
  rw [Sept8.sig2_J n hpr w hw1 hw7]
  have e1 : (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 4)) = (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept4.psi n LibInt.intR w) 2) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept4.psi n LibInt.intR w) 4)) := by rw [Sept8.JJ n LibInt.intR w 2 4, ph7_int]
  have e2 : (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept4.psi n LibInt.intR w) 1) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept4.psi n LibInt.intR w) 2)) = (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 1) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2)) := by rw [Sept8.JJ n LibInt.intR w 1 2, ph7_int]
  rw [e1, ← Sept7.J_2_1 n LibInt.intR hpr w hw1 hw7, Quint10.j2_swap (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept4.psi n LibInt.intR w) 2) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept4.psi n LibInt.intR w) 1), e2]
  unfold CharSumGen.J2
  exact sumK_ext (Cyclo7.cyc7 LibInt.intR) _ _ (fun t => by unfold CharSumGen.psp; rw [Sept8.pw1]) _

/-- **A = ph7(J² J'² σ₃J)**, J = J(χ, χ), J' = J(χ, χ²) = σ₂J'. -/
theorem sept_A'' (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) {R : Type} (T : CRing R) : CharSumGen.jpr (Cyclo7.cyc7 T) (2 * (7 * n + 6)) (Sept4.psi n T w) 5 = Sept4.ph7 T ((Cyclo7.cyc7 LibInt.intR).mul ((Cyclo7.cyc7 LibInt.intR).mul ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (Sept2.chi7 n w)) (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (Sept2.chi7 n w))) ((Cyclo7.cyc7 LibInt.intR).mul (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2)) (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (CharSumGen.psp (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) 2)))) (Sept8.sig3 (CharSumGen.J2 (Cyclo7.cyc7 LibInt.intR) (2 * (7 * n + 6)) (Sept2.chi7 n w) (Sept2.chi7 n w)))) := by
  rw [Sept8.sept_A' n T hpr w hw1 hw7, sig2_JY n hpr w hw1 hw7]

end Sept12

#print axioms Sept12.add1
#print axioms Sept12.castN_int
#print axioms Sept12.castZ_int
#print axioms Sept12.ph7_int
#print axioms Sept12.sig2_JY
#print axioms Sept12.sept_A''
