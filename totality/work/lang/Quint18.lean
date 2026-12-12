/-
  lang/Quint18 — T49, cycle 766 (ℓ = 5 symbol project, step 18): **J² σ₂(J) ≡ −1 (mod 5)** for the quintic Jacobi sum J = J(χ, χ)
  (the primary normalisation behind Eisenstein's law; ℓ = 3 analogue: JacobiPrimary).
    gauss_frob'    in characteristic q:  G_ψ^q = ψ(q⁻¹)^q · G_(ψ^q)        (GaussFrobN without ψ^q = ψ)
    Q5_ne          5 ≠ 0 in 𝔽_p (p = 10n + 11)
    quint_primary  in 𝔽₅[ζ₅] (ψ = ph5 ∘ χ):  G⁵ = A·X (CharSumGen.gpow_n) has ζ¹-coefficient −A, while G⁵ = ψ(5⁻¹)⁵ G_(ψ⁵) has
                   ζ¹-coefficient ψ⁵(1) = 1 (ψ⁵ = 1 off 0, Quint10.psi5); so A = ph5(J² σ₂J) = −1 in 𝔽₅[ζ₅]
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint17
import lang.CubicFive

namespace Quint18

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing GroupRingFrob Frobenius

section Gen
variable {S : Type} (E : CRing S) (j : Nat)

/-- **G_ψ^q = ψ(q⁻¹)^q · G_(ψ^q)** in characteristic q (no assumption ψ^q = ψ). -/
theorem gauss_frob' (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (k : Nat) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1)
    (hE : nsm E (k + 1 + 1) E.one = E.zero) (ψ : Zp (j + 1) → S)
    (hmul : ∀ a b, ψ ((ring (j + 1)).mul a b) = E.mul (ψ a) (ψ b))
    (hQ : nsm (ring (j + 1)) (k + 1 + 1) (ring (j + 1)).one ≠ (ring (j + 1)).zero) :
    pw (gring E (j + 1)) (gauss E j ψ) (k + 1 + 1) =
      gmul E (j + 1) (mono E (j + 1) (ring (j + 1)).zero (pw E (ψ (pw (ring (j + 1)) (nsm (ring (j + 1)) (k + 1 + 1) (ring (j + 1)).one) j)) (k + 1 + 1)))
        (gauss E j (fun a => pw E (ψ a) (k + 1 + 1))) := by
  generalize hQd : nsm (ring (j + 1)) (k + 1 + 1) (ring (j + 1)).one = Q at hQ
  have hinv := inv_exists j hpr Q hQ
  generalize hQi : pw (ring (j + 1)) Q j = Qi at hinv
  have hL : pw (gring E (j + 1)) (gauss E j ψ) (k + 1 + 1) = sumK (gring E (j + 1)) (fun a => mono E (j + 1) ((ring (j + 1)).mul Q a) (pw E (ψ a) (k + 1 + 1))) (L (j + 1)) := by
    unfold gauss
    rw [frob_sum E (j + 1) k hq hE]
    apply sumK_ext; intro a
    rw [mono_pow, nsm_eq_mul, hQd]
  have hc := CMInert.complete_allZ (j + 1) (gring E (j + 1))
  have hre := reindex (gring E (j + 1)) (L (j + 1)) hc (fun b => (ring (j + 1)).mul Qi b) (fun a => (ring (j + 1)).mul Q a)
    (fun b => by show (ring (j + 1)).mul Q ((ring (j + 1)).mul Qi b) = b
                 calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) b := by lib_ring
                   _ = b := by rw [hinv]; lib_ring)
    (fun a => by show (ring (j + 1)).mul Qi ((ring (j + 1)).mul Q a) = a
                 calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) a := by lib_ring
                   _ = a := by rw [hinv]; lib_ring)
    (fun a => mono E (j + 1) ((ring (j + 1)).mul Q a) (pw E (ψ a) (k + 1 + 1)))
  rw [hL, ← hre]
  unfold gauss
  show _ = (gring E (j + 1)).mul (mono E (j + 1) (ring (j + 1)).zero (pw E (ψ Qi) (k + 1 + 1))) (sumK (gring E (j + 1)) (fun a => mono E (j + 1) a (pw E (ψ a) (k + 1 + 1))) (L (j + 1)))
  rw [mul_sumK]
  apply sumK_ext; intro b
  show _ = gmul E (j + 1) (mono E (j + 1) (ring (j + 1)).zero (pw E (ψ Qi) (k + 1 + 1))) (mono E (j + 1) b (pw E (ψ b) (k + 1 + 1)))
  rw [mono_mul, ← pw_mul, ← hmul]
  have e1 : (ring (j + 1)).mul Q ((ring (j + 1)).mul Qi b) = (ring (j + 1)).add (ring (j + 1)).zero b := by
    calc _ = (ring (j + 1)).mul ((ring (j + 1)).mul Qi Q) b := by lib_ring
      _ = _ := by rw [hinv]; lib_ring
  rw [e1]
end Gen

variable (n : Nat)

theorem Q5_ne : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero := fun e => by
  have h := congrArg Subtype.val e
  rw [nsm_one_val, md_small _ (3 + 1 + 1) (by rw [show 2 * (5 * n + 4) + 1 + 1 + 1 = (3 + 1 + 1) + (10 * n + 5) + 1 by lib_nat]; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))] at h
  exact Nat.noConfusion h

/-- **J² σ₂(J) ≡ −1 (mod 5)**: the reduction of A = J(χ,χ)² σ₂J(χ,χ) to 𝔽₅[ζ₅] is −1. -/
theorem quint_primary (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : Quint6.ph5 (ring 4) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (Quint11.sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) = (Cyclo5.cyc5 (ring 4)).neg (Cyclo5.cyc5 (ring 4)).one := by
  have hG := CharSumGen.gpow_n (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4)) hpr (Quint6.psi n (ring 4) w) (Quint6.psi_mul n (ring 4) hpr w hw1 hw5) (Quint6.psi_one n (ring 4) hpr w hw1 hw5) (Quint6.psi_zero n (ring 4) w)
    (Quint6.psi_sum n (ring 4) hpr w hw1 hw5) 3 (Quint6.psi_nt n (ring 4) hpr w hw1 hw5) (Quint6.psi_inv n (ring 4) hpr w hw1 hw5)
  have hF := gauss_frob' (Cyclo5.cyc5 (ring 4)) ((2 * (5 * n + 4)) + 1) hpr 3 CubicFive.five_prime (Quint2.charq5 3) (Quint6.psi n (ring 4) w) (Quint6.psi_mul n (ring 4) hpr w hw1 hw5) (Q5_ne n)
  rw [CharSumGen.gauss_Gv, CharSumGen.gauss_Gv] at hF
  have hneg : (Quint6.psi n (ring 4) w) (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (Cyclo5.cyc5 (ring 4)).one := by rw [JacRefl.iv_neg1 (2 * (5 * n + 4)) hpr, Quint10.psi_neg1 n (ring 4) hpr w hw1 hw5]
  have e1 : gt (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4) + 1 + 1) (pw (gring (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4) + 1 + 1)) (CharSumGen.Gv (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w)) (3 + 2)) (ring (2 * (5 * n + 4) + 1 + 1)).one
      = (Cyclo5.cyc5 (ring 4)).mul ((Cyclo5.cyc5 (ring 4)).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w) 3) (Cyclo5.cyc5 (ring 4)).one) ((Cyclo5.cyc5 (ring 4)).neg (Cyclo5.cyc5 (ring 4)).one) := by
    rw [hG, hneg, JacobiNorm.mono0_mulg, CharSumGen.gt_X]
    unfold delta; rw [ite_neg' _ _ (PowerSum.one_ne_zero' _)]; lib_ring
  have e2 : gt (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4) + 1 + 1) (pw (gring (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4) + 1 + 1)) (CharSumGen.Gv (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w)) (3 + 2)) (ring (2 * (5 * n + 4) + 1 + 1)).one
      = (Cyclo5.cyc5 (ring 4)).mul (pw (Cyclo5.cyc5 (ring 4)) ((Quint6.psi n (ring 4) w) (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1))) (3 + 1 + 1)) (pw (Cyclo5.cyc5 (ring 4)) ((Quint6.psi n (ring 4) w) (ring (2 * (5 * n + 4) + 1 + 1)).one) (3 + 1 + 1)) := by
    rw [show pw (gring (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4) + 1 + 1)) (CharSumGen.Gv (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w)) (3 + 2) = pw (gring (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4) + 1 + 1)) (CharSumGen.Gv (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w)) (3 + 1 + 1) from rfl, hF, JacobiNorm.mono0_mulg]
    unfold CharSumGen.Gv; rw [gt_tb]
  have hinv := CharSumGen.iv_mul (2 * (5 * n + 4)) hpr (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (Q5_ne n)
  have hQi0 : (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' ((2 * (5 * n + 4)) + 1) (by
    calc (ring (2 * (5 * n + 4) + 1 + 1)).one = (ring (2 * (5 * n + 4) + 1 + 1)).mul (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) := hinv.symm
      _ = (ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).zero (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) := by rw [e]
      _ = (ring (2 * (5 * n + 4) + 1 + 1)).zero := by lib_ring)
  have h5 : pw (Cyclo5.cyc5 (ring 4)) ((Quint6.psi n (ring 4) w) (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1))) (3 + 1 + 1) = (Cyclo5.cyc5 (ring 4)).one := Quint10.psi5 n (ring 4) hpr w hw1 hw5 (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (3 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) hQi0
  have h1 : pw (Cyclo5.cyc5 (ring 4)) ((Quint6.psi n (ring 4) w) (ring (2 * (5 * n + 4) + 1 + 1)).one) (3 + 1 + 1) = (Cyclo5.cyc5 (ring 4)).one := by rw [Quint6.psi_one n (ring 4) hpr w hw1 hw5]; exact CubicChar.pw_one'' (Cyclo5.cyc5 (ring 4)) _
  have hA := e1.symm.trans e2
  rw [h5, h1] at hA
  rw [← Quint11.quint_A' n (ring 4) hpr w hw1 hw5]
  calc CharSumGen.jpr (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w) 3 = (Cyclo5.cyc5 (ring 4)).neg ((Cyclo5.cyc5 (ring 4)).mul ((Cyclo5.cyc5 (ring 4)).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring 4)) (2 * (5 * n + 4)) (Quint6.psi n (ring 4) w) 3) (Cyclo5.cyc5 (ring 4)).one) ((Cyclo5.cyc5 (ring 4)).neg (Cyclo5.cyc5 (ring 4)).one)) := by lib_ring
    _ = (Cyclo5.cyc5 (ring 4)).neg ((Cyclo5.cyc5 (ring 4)).mul (Cyclo5.cyc5 (ring 4)).one (Cyclo5.cyc5 (ring 4)).one) := by rw [hA]
    _ = (Cyclo5.cyc5 (ring 4)).neg (Cyclo5.cyc5 (ring 4)).one := by lib_ring

end Quint18

#print axioms Quint18.gauss_frob'
#print axioms Quint18.Q5_ne
#print axioms Quint18.quint_primary
