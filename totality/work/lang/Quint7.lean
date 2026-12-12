/-
  lang/Quint7 — T49, cycle 754 (ℓ = 5 symbol project, step 7): **the quintic residue criterion at q ≡ 4 (mod 5)**.
  p = 10n + 11, χ the quintic character (Quint4) reduced to ψ = ph5 ∘ χ with values in 𝔽_q[ζ₅] (Quint6), q = 5m + 4 prime, q ≠ p:
    frob_bar            ψ(a)^q = ψ(a)⁴ = ψ(a⁻¹)       (ζ^q = ζ⁴ = ζ̄ in 𝔽_q[ζ₅], Quint3.zt_mod)
    quint_recip_inert   ψ(q) = A^(m+1) p^m  in 𝔽_q[ζ₅],  A = J(ψ, ψ) J(ψ², ψ) J(ψ³, ψ)   (CharSumGen.nth_recip_inert, n = 5)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint6
import lang.NthRecipInert

namespace Quint7

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable (n m : Nat)

/-- ψ(a)^q = ψ(a)⁴ for q = 5m + 4. -/
theorem frob_bar (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (a : Zp (2 * (5 * n + 4) + 1 + 1)) : pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) ((Quint6.psi n (ring (5 * m + 2 + 1)) w) a) (5 * m + 2 + 1 + 1) = pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) ((Quint6.psi n (ring (5 * m + 2 + 1)) w) a) 4 := by
  by_cases ha : a = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [ha, Quint6.psi_zero]
    exact (HasseCM.pw_zero_succ (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (5 * m + 2 + 1)).trans (HasseCM.pw_zero_succ (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) 3).symm
  match Quint4.exists_i n hpr w hw1 hw5 a ha with
  | ⟨i, hi, ei⟩ =>
    have hv : (Quint6.psi n (ring (5 * m + 2 + 1)) w) a = pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (Quint2.zt (ring (5 * m + 2 + 1))) i := by
      unfold Quint6.psi; rw [Quint4.val_of n hpr w hw1 hw5 a ha i hi ei, ← Quint6.ph5_pow, Quint6.ph5_zeta]
    rw [hv, TwoPower.pwpow, TwoPower.pwpow, show i * (5 * m + 2 + 1 + 1) = 5 * (i * m) + i * 4 by lib_nat, Quint3.zt_mod]

theorem psi_iv_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (Quint6.psi n (ring (5 * m + 2 + 1)) w) (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).one := by
  unfold Quint6.psi
  rw [show Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = Quint5.chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) from rfl, Quint5.chib_neg1 n hpr w hw1 hw5, Quint6.ph5_one]

/-- **Quintic residue criterion at q = 5m + 4**: ψ(q) = A^(m+1) p^m in 𝔽_q[ζ₅], A = ∏_{i≤3} J(ψ^i, ψ). -/
theorem quint_recip_inert (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) :
    (Quint6.psi n (ring (5 * m + 2 + 1)) w) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (CharSumGen.jpr (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (5 * m + 2 + 1)) w) 3) (m + 1)) (pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (CharSumGen.Pp (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (2 * (5 * n + 4))) m) := by
  have h := CharSumGen.nth_recip_inert (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (2 * (5 * n + 4)) hpr (Quint6.psi n (ring (5 * m + 2 + 1)) w) (Quint6.psi_mul n (ring (5 * m + 2 + 1)) hpr w hw1 hw5) (Quint6.psi_one n (ring (5 * m + 2 + 1)) hpr w hw1 hw5) (Quint6.psi_zero n (ring (5 * m + 2 + 1)) w)
    (Quint6.psi_sum n (ring (5 * m + 2 + 1)) hpr w hw1 hw5) 3 (Quint6.psi_nt n (ring (5 * m + 2 + 1)) hpr w hw1 hw5) (Quint6.psi_inv n (ring (5 * m + 2 + 1)) hpr w hw1 hw5) (5 * m + 2) hq (Quint2.charq5 (5 * m + 2))
    (fun a => (frob_bar n m hpr w hw1 hw5 a).trans (Quint6.psi_inv n (ring (5 * m + 2 + 1)) hpr w hw1 hw5 a)) hQ m (by lib_nat)
  rw [psi_iv_neg1 n m hpr w hw1 hw5] at h
  rw [show (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (5 * m + 2 + 1)) w) 3) (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).one = CharSumGen.jpr (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (5 * m + 2 + 1)) w) 3 by lib_ring] at h
  exact (show (Quint6.psi n (ring (5 * m + 2 + 1)) w) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul ((Quint6.psi n (ring (5 * m + 2 + 1)) w) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one)) (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).one by lib_ring).trans h

end Quint7

#print axioms Quint7.frob_bar
#print axioms Quint7.psi_iv_neg1
#print axioms Quint7.quint_recip_inert
