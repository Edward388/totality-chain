/-
  lang/Quint9 — T49, cycle 756 (ℓ = 5 symbol project, step 9): **the quintic residue criterion at every prime q ≠ 5, p**.
  p = 10n + 11, ψ = ph5 ∘ χ with values in 𝔽_q[ζ₅] (Quint6), q prime with q⁴ = 5M + 1 (every q ≠ 5: q has order 1, 2 or 4 mod 5):
    frob_fix4           ψ(a)^(q⁴) = ψ(a)            (ζ^(q⁴) = ζ, Quint3.zt_mod)
    quint_recip_all     ψ(q⁻⁴) = (A p)^M  in 𝔽_q[ζ₅],  A = J(ψ, ψ) J(ψ², ψ) J(ψ³, ψ)   (CharSumGen.nth_recip_pow, n = 5, e = 4)
  This covers the classes q ≡ 2, 3 (mod 5) left open by Quint7 / Quint8.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint8
import lang.NthRecipPow

namespace Quint9

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable (n k : Nat)

/-- ψ(a)^(q⁴) = ψ(a) when q⁴ = 5M + 1. -/
theorem frob_fix4 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (M : Nat) (hM : ((k + 1 + 1) ^ 4) = 5 * M + 1) (a : Zp (2 * (5 * n + 4) + 1 + 1)) : pw (Cyclo5.cyc5 (ring (k + 1))) ((Quint6.psi n (ring (k + 1)) w) a) ((k + 1 + 1) ^ 4) = (Quint6.psi n (ring (k + 1)) w) a := by
  rw [hM]
  by_cases ha : a = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [ha, Quint6.psi_zero]
    exact HasseCM.pw_zero_succ (Cyclo5.cyc5 (ring (k + 1))) (5 * M)
  match Quint4.exists_i n hpr w hw1 hw5 a ha with
  | ⟨i, hi, ei⟩ =>
    have hv : (Quint6.psi n (ring (k + 1)) w) a = pw (Cyclo5.cyc5 (ring (k + 1))) (Quint2.zt (ring (k + 1))) i := by
      unfold Quint6.psi; rw [Quint4.val_of n hpr w hw1 hw5 a ha i hi ei, ← Quint6.ph5_pow, Quint6.ph5_zeta]
    rw [hv, TwoPower.pwpow, show i * (5 * M + 1) = 5 * (i * M) + i by lib_nat, Quint3.zt_mod]

theorem psi_iv_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (Quint6.psi n (ring (k + 1)) w) (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (Cyclo5.cyc5 (ring (k + 1))).one := by
  unfold Quint6.psi
  rw [show Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = Quint5.chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) from rfl, Quint5.chib_neg1 n hpr w hw1 hw5, Quint6.ph5_one]

/-- **Quintic residue criterion at every prime q with q⁴ = 5M + 1**: ψ(q⁻⁴) = (A p)^M in 𝔽_q[ζ₅], A = ∏_{i≤3} J(ψ^i, ψ). -/
theorem quint_recip_all (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) ((k + 1 + 1) ^ 4) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) (M : Nat) (hM : ((k + 1 + 1) ^ 4) = 5 * M + 1) :
    (Quint6.psi n (ring (k + 1)) w) (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) ((k + 1 + 1) ^ 4) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) = pw (Cyclo5.cyc5 (ring (k + 1))) ((Cyclo5.cyc5 (ring (k + 1))).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring (k + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (k + 1)) w) 3) (CharSumGen.Pp (Cyclo5.cyc5 (ring (k + 1))) (2 * (5 * n + 4)))) M := by
  have h := CharSumGen.nth_recip_pow (Cyclo5.cyc5 (ring (k + 1))) (2 * (5 * n + 4)) hpr (Quint6.psi n (ring (k + 1)) w) (Quint6.psi_mul n (ring (k + 1)) hpr w hw1 hw5) (Quint6.psi_one n (ring (k + 1)) hpr w hw1 hw5) (Quint6.psi_zero n (ring (k + 1)) w)
    (Quint6.psi_sum n (ring (k + 1)) hpr w hw1 hw5) 3 (Quint6.psi_nt n (ring (k + 1)) hpr w hw1 hw5) (Quint6.psi_inv n (ring (k + 1)) hpr w hw1 hw5) k hq (Quint2.charq5 k) 4
    (frob_fix4 n k hpr w hw1 hw5 M hM) hQ M hM
  rw [psi_iv_neg1 n k hpr w hw1 hw5] at h
  rw [show (Cyclo5.cyc5 (ring (k + 1))).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring (k + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (k + 1)) w) 3) (Cyclo5.cyc5 (ring (k + 1))).one = CharSumGen.jpr (Cyclo5.cyc5 (ring (k + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (k + 1)) w) 3 by lib_ring] at h
  exact h

end Quint9

#print axioms Quint9.frob_fix4
#print axioms Quint9.psi_iv_neg1
#print axioms Quint9.quint_recip_all
