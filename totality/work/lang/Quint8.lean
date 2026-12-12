/-
  lang/Quint8 — T49, cycle 755 (ℓ = 5 symbol project, step 8): **the quintic residue criterion at q ≡ 1 (mod 5)**.
  p = 10n + 11, ψ = ph5 ∘ χ with values in 𝔽_q[ζ₅] (Quint6), q = 5(m + 1) + 1 prime, q ≠ p:
    frob_fix           ψ(a)^q = ψ(a)              (ζ^q = ζ in 𝔽_q[ζ₅], Quint3.zt_mod)
    quint_recip_split  ψ(q⁻¹) = (A p)^(m+1)  in 𝔽_q[ζ₅],  A = J(ψ, ψ) J(ψ², ψ) J(ψ³, ψ)   (CharSumGen.nth_recip, n = 5)
  With Quint7 (q ≡ 4) this is the quintic analogue of CubicRecip / QuartRecip in the classes 1 and −1 mod 5.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint7

namespace Quint8

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable (n m : Nat)

/-- ψ(a)^q = ψ(a) for q = 5(m + 1) + 1. -/
theorem frob_fix (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (a : Zp (2 * (5 * n + 4) + 1 + 1)) : pw (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) ((Quint6.psi n (ring (5 * m + 4 + 1)) w) a) (5 * m + 4 + 1 + 1) = (Quint6.psi n (ring (5 * m + 4 + 1)) w) a := by
  by_cases ha : a = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [ha, Quint6.psi_zero]
    exact HasseCM.pw_zero_succ (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (5 * m + 4 + 1)
  match Quint4.exists_i n hpr w hw1 hw5 a ha with
  | ⟨i, hi, ei⟩ =>
    have hv : (Quint6.psi n (ring (5 * m + 4 + 1)) w) a = pw (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (Quint2.zt (ring (5 * m + 4 + 1))) i := by
      unfold Quint6.psi; rw [Quint4.val_of n hpr w hw1 hw5 a ha i hi ei, ← Quint6.ph5_pow, Quint6.ph5_zeta]
    rw [hv, TwoPower.pwpow, show i * (5 * m + 4 + 1 + 1) = 5 * (i * m + i) + i by lib_nat, Quint3.zt_mod]

theorem psi_iv_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (Quint6.psi n (ring (5 * m + 4 + 1)) w) (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (Cyclo5.cyc5 (ring (5 * m + 4 + 1))).one := by
  unfold Quint6.psi
  rw [show Quint4.chi5 n w (CharSumGen.iv (2 * (5 * n + 4)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = Quint5.chib n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) from rfl, Quint5.chib_neg1 n hpr w hw1 hw5, Quint6.ph5_one]

/-- **Quintic residue criterion at q = 5(m + 1) + 1**: ψ(q⁻¹) = (A p)^(m+1) in 𝔽_q[ζ₅], A = ∏_{i≤3} J(ψ^i, ψ). -/
theorem quint_recip_split (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 4 + 1 + 1) → d = 1 ∨ d = 5 * m + 4 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 4 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) :
    (Quint6.psi n (ring (5 * m + 4 + 1)) w) (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 4 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)) = pw (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) ((Cyclo5.cyc5 (ring (5 * m + 4 + 1))).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (5 * m + 4 + 1)) w) 3) (CharSumGen.Pp (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (2 * (5 * n + 4)))) (m + 1) := by
  have h := CharSumGen.nth_recip (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (2 * (5 * n + 4)) hpr (Quint6.psi n (ring (5 * m + 4 + 1)) w) (Quint6.psi_mul n (ring (5 * m + 4 + 1)) hpr w hw1 hw5) (Quint6.psi_one n (ring (5 * m + 4 + 1)) hpr w hw1 hw5) (Quint6.psi_zero n (ring (5 * m + 4 + 1)) w)
    (Quint6.psi_sum n (ring (5 * m + 4 + 1)) hpr w hw1 hw5) 3 (Quint6.psi_nt n (ring (5 * m + 4 + 1)) hpr w hw1 hw5) (Quint6.psi_inv n (ring (5 * m + 4 + 1)) hpr w hw1 hw5) (5 * m + 4) hq (Quint2.charq5 (5 * m + 4))
    (frob_fix n m hpr w hw1 hw5) hQ (m + 1) (by lib_nat)
  rw [psi_iv_neg1 n m hpr w hw1 hw5] at h
  rw [show (Cyclo5.cyc5 (ring (5 * m + 4 + 1))).mul (CharSumGen.jpr (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (5 * m + 4 + 1)) w) 3) (Cyclo5.cyc5 (ring (5 * m + 4 + 1))).one = CharSumGen.jpr (Cyclo5.cyc5 (ring (5 * m + 4 + 1))) (2 * (5 * n + 4)) (Quint6.psi n (ring (5 * m + 4 + 1)) w) 3 by lib_ring] at h
  exact h

end Quint8

#print axioms Quint8.frob_fix
#print axioms Quint8.psi_iv_neg1
#print axioms Quint8.quint_recip_split
