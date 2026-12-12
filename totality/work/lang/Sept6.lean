/-
  lang/Sept6 — T49, cycle 776 (ℓ = 7, step 6): **the product A = ∏_{i≤5} J(ψ^i, ψ) of the septic residue criterion is ≡ −1 (mod 7)**
  (primary normalisation; ℓ = 5 analogue Quint18). Over E = 𝔽₇[ζ₇] with ψ = ph7 ∘ χ: CharSumGen.gpow_n gives G⁷ = A·X (ζ¹-coefficient −A),
  Quint18.gauss_frob' gives G⁷ = ψ(7⁻¹)⁷ G_(ψ⁷) (ζ¹-coefficient ψ⁷(1) = 1, ψ⁷ = 1 off 0), so A = −1 in 𝔽₇[ζ₇].
    Q7_ne, psi7, psi_neg1, sept_primary
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Sept5
import lang.Quint18
import lang.CubicSeven

namespace Sept6

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing GroupRingFrob Frobenius

variable (n : Nat)

theorem Q7_ne : (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) ≠ (ring (2 * (7 * n + 6) + 1 + 1)).zero := fun e => by
  have h := congrArg Subtype.val e
  rw [nsm_one_val, md_small _ (5 + 1 + 1) (by rw [show 2 * (7 * n + 6) + 1 + 1 + 1 = (5 + 1 + 1) + (14 * n + 7) + 1 by lib_nat]; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))] at h
  exact Nat.noConfusion h

section Gen
variable {R : Type} (K : CRing R)

theorem psi7 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (x : Zp (2 * (7 * n + 6) + 1 + 1)) (hx : x ≠ (ring (2 * (7 * n + 6) + 1 + 1)).zero) : pw (Cyclo7.cyc7 K) (Sept4.psi n K w x) (5 + 1 + 1) = (Cyclo7.cyc7 K).one := by
  show (Cyclo7.cyc7 K).mul (pw (Cyclo7.cyc7 K) (Sept4.psi n K w x) (5 + 1)) (Sept4.psi n K w x) = _
  rw [Sept4.psi_inv n K hpr w hw1 hw7, ← Sept4.psi_mul n K hpr w hw1 hw7, CharSumGen.iv_mul (2 * (7 * n + 6)) hpr x hx, Sept4.psi_one n K hpr w hw1 hw7]

theorem psi_neg1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : Sept4.psi n K w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) = (Cyclo7.cyc7 K).one := by
  unfold Sept4.psi; rw [Sept2.chi7_neg1 n hpr w hw1 hw7, Sept4.ph7_one]
end Gen

/-- **A = ∏_{i≤5} J(ψ^i, ψ) ≡ −1 (mod 7).** -/
theorem sept_primary (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : CharSumGen.jpr (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w) 5 = (Cyclo7.cyc7 (ring 6)).neg (Cyclo7.cyc7 (ring 6)).one := by
  have hG := CharSumGen.gpow_n (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6)) hpr (Sept4.psi n (ring 6) w) (Sept4.psi_mul n (ring 6) hpr w hw1 hw7) (Sept4.psi_one n (ring 6) hpr w hw1 hw7) (Sept4.psi_zero n (ring 6) w)
    (Sept4.psi_sum n (ring 6) hpr w hw1 hw7) 5 (Sept4.psi_nt n (ring 6) hpr w hw1 hw7) (Sept4.psi_inv n (ring 6) hpr w hw1 hw7)
  have hF := Quint18.gauss_frob' (Cyclo7.cyc7 (ring 6)) ((2 * (7 * n + 6)) + 1) hpr 5 CubicSeven.seven_prime (Sept5.charq7 5) (Sept4.psi n (ring 6) w) (Sept4.psi_mul n (ring 6) hpr w hw1 hw7) (Q7_ne n)
  rw [CharSumGen.gauss_Gv, CharSumGen.gauss_Gv] at hF
  have hneg : (Sept4.psi n (ring 6) w) (CharSumGen.iv (2 * (7 * n + 6)) ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) = (Cyclo7.cyc7 (ring 6)).one := by rw [JacRefl.iv_neg1 (2 * (7 * n + 6)) hpr, psi_neg1 n (ring 6) hpr w hw1 hw7]
  have e1 : gt (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6) + 1 + 1) (pw (gring (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6) + 1 + 1)) (CharSumGen.Gv (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w)) (5 + 2)) (ring (2 * (7 * n + 6) + 1 + 1)).one
      = (Cyclo7.cyc7 (ring 6)).mul ((Cyclo7.cyc7 (ring 6)).mul (CharSumGen.jpr (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w) 5) (Cyclo7.cyc7 (ring 6)).one) ((Cyclo7.cyc7 (ring 6)).neg (Cyclo7.cyc7 (ring 6)).one) := by
    rw [hG, hneg, JacobiNorm.mono0_mulg, CharSumGen.gt_X]
    unfold delta; rw [ite_neg' _ _ (PowerSum.one_ne_zero' _)]; lib_ring
  have e2 : gt (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6) + 1 + 1) (pw (gring (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6) + 1 + 1)) (CharSumGen.Gv (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w)) (5 + 2)) (ring (2 * (7 * n + 6) + 1 + 1)).one
      = (Cyclo7.cyc7 (ring 6)).mul (pw (Cyclo7.cyc7 (ring 6)) ((Sept4.psi n (ring 6) w) (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1))) (5 + 1 + 1)) (pw (Cyclo7.cyc7 (ring 6)) ((Sept4.psi n (ring 6) w) (ring (2 * (7 * n + 6) + 1 + 1)).one) (5 + 1 + 1)) := by
    rw [show pw (gring (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6) + 1 + 1)) (CharSumGen.Gv (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w)) (5 + 2) = pw (gring (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6) + 1 + 1)) (CharSumGen.Gv (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w)) (5 + 1 + 1) from rfl, hF, JacobiNorm.mono0_mulg]
    unfold CharSumGen.Gv; rw [gt_tb]
  have hinv := CharSumGen.iv_mul (2 * (7 * n + 6)) hpr (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) (Q7_ne n)
  have hQi0 : (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1)) ≠ (ring (2 * (7 * n + 6) + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' ((2 * (7 * n + 6)) + 1) (by
    calc (ring (2 * (7 * n + 6) + 1 + 1)).one = (ring (2 * (7 * n + 6) + 1 + 1)).mul (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) := hinv.symm
      _ = (ring (2 * (7 * n + 6) + 1 + 1)).mul (ring (2 * (7 * n + 6) + 1 + 1)).zero (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) := by rw [e]
      _ = (ring (2 * (7 * n + 6) + 1 + 1)).zero := by lib_ring)
  have h5 : pw (Cyclo7.cyc7 (ring 6)) ((Sept4.psi n (ring 6) w) (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1))) (5 + 1 + 1) = (Cyclo7.cyc7 (ring 6)).one := psi7 n (ring 6) hpr w hw1 hw7 (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) (5 + 1 + 1) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1)) hQi0
  have h1 : pw (Cyclo7.cyc7 (ring 6)) ((Sept4.psi n (ring 6) w) (ring (2 * (7 * n + 6) + 1 + 1)).one) (5 + 1 + 1) = (Cyclo7.cyc7 (ring 6)).one := by rw [Sept4.psi_one n (ring 6) hpr w hw1 hw7]; exact CubicChar.pw_one'' (Cyclo7.cyc7 (ring 6)) _
  have hA := e1.symm.trans e2
  rw [h5, h1] at hA
  calc CharSumGen.jpr (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w) 5 = (Cyclo7.cyc7 (ring 6)).neg ((Cyclo7.cyc7 (ring 6)).mul ((Cyclo7.cyc7 (ring 6)).mul (CharSumGen.jpr (Cyclo7.cyc7 (ring 6)) (2 * (7 * n + 6)) (Sept4.psi n (ring 6) w) 5) (Cyclo7.cyc7 (ring 6)).one) ((Cyclo7.cyc7 (ring 6)).neg (Cyclo7.cyc7 (ring 6)).one)) := by lib_ring
    _ = (Cyclo7.cyc7 (ring 6)).neg ((Cyclo7.cyc7 (ring 6)).mul (Cyclo7.cyc7 (ring 6)).one (Cyclo7.cyc7 (ring 6)).one) := by rw [hA]
    _ = (Cyclo7.cyc7 (ring 6)).neg (Cyclo7.cyc7 (ring 6)).one := by lib_ring

end Sept6

#print axioms Sept6.Q7_ne
#print axioms Sept6.psi7
#print axioms Sept6.psi_neg1
#print axioms Sept6.sept_primary
