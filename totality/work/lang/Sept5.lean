/-
  lang/Sept5 — T49, cycle 756 (ℓ = 7, step 5): **the septic residue criterion at every prime q ≠ 7, p**.
  p = 14n + 15, ψ = ph7 ∘ χ with values in 𝔽_q[ζ₇] (Sept4), q prime with q⁶ = 7M + 1 (every q ≠ 7):
    frob_fix6           ψ(a)^(q⁶) = ψ(a)            (ζ^(q⁶) = ζ, Sept4.zt_mod7T)
    sept_recip_all     ψ(q⁻⁶) = (A p)^M  in 𝔽_q[ζ₇],  A = ∏_{i≤5} J(ψ^i, ψ)   (CharSumGen.nth_recip_pow, n = 7, e = 6)
    charq7              q·1 = 0 in 𝔽_q[ζ₇]
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Sept4
import lang.NthRecipPow

namespace Sept5

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob


theorem charq7 (j : Nat) : nsm (Cyclo7.cyc7 (ring (j + 1))) (j + 1 + 1) (Cyclo7.cyc7 (ring (j + 1))).one = (Cyclo7.cyc7 (ring (j + 1))).zero := by
  have h := char_p (j + 1)
  have z : ∀ m, nsm (ring (j + 1)) m (ring (j + 1)).zero = (ring (j + 1)).zero := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => show (ring (j + 1)).add (nsm (ring (j + 1)) m (ring (j + 1)).zero) (ring (j + 1)).zero = _; rw [ih, DetChain.add_zero' (ring (j + 1))]
  have hn : ∀ m, nsm (Cyclo7.cyc7 (ring (j + 1))) m (Cyclo7.cyc7 (ring (j + 1))).one =
      (nsm (ring (j + 1)) m (ring (j + 1)).one, nsm (ring (j + 1)) m (ring (j + 1)).zero, nsm (ring (j + 1)) m (ring (j + 1)).zero,
        nsm (ring (j + 1)) m (ring (j + 1)).zero, nsm (ring (j + 1)) m (ring (j + 1)).zero, nsm (ring (j + 1)) m (ring (j + 1)).zero) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      show (Cyclo7.cyc7 (ring (j + 1))).add (nsm (Cyclo7.cyc7 (ring (j + 1))) m (Cyclo7.cyc7 (ring (j + 1))).one) (Cyclo7.cyc7 (ring (j + 1))).one = _
      rw [ih]; rfl
  rw [hn, h, z]; rfl

variable (n k : Nat)

/-- ψ(a)^(q⁶) = ψ(a) when q⁶ = 7M + 1. -/
theorem frob_fix6 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (M : Nat) (hM : ((k + 1 + 1) ^ 6) = 7 * M + 1) (a : Zp (2 * (7 * n + 6) + 1 + 1)) : pw (Cyclo7.cyc7 (ring (k + 1))) ((Sept4.psi n (ring (k + 1)) w) a) ((k + 1 + 1) ^ 6) = (Sept4.psi n (ring (k + 1)) w) a := by
  rw [hM]
  by_cases ha : a = (ring (2 * (7 * n + 6) + 1 + 1)).zero
  · rw [ha, Sept4.psi_zero]
    exact HasseCM.pw_zero_succ (Cyclo7.cyc7 (ring (k + 1))) (7 * M)
  match Sept2.exists_i n hpr w hw1 hw7 a ha with
  | ⟨i, hi, ei⟩ =>
    have hv : (Sept4.psi n (ring (k + 1)) w) a = pw (Cyclo7.cyc7 (ring (k + 1))) (Sept4.ztT (ring (k + 1))) i := by
      unfold Sept4.psi; rw [Sept2.val_of n hpr w hw1 hw7 a ha i hi ei, ← Sept4.ph7_pow, Sept4.ph7_zeta]
    rw [hv, TwoPower.pwpow, show i * (7 * M + 1) = 7 * (i * M) + i by lib_nat, Sept4.zt_mod7T]

theorem psi_iv_neg1 (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) : (Sept4.psi n (ring (k + 1)) w) (CharSumGen.iv (2 * (7 * n + 6)) ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) = (Cyclo7.cyc7 (ring (k + 1))).one := by
  unfold Sept4.psi
  rw [show Sept2.chi7 n w (CharSumGen.iv (2 * (7 * n + 6)) ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one)) = Sept3.chib n w ((ring (2 * (7 * n + 6) + 1 + 1)).neg (ring (2 * (7 * n + 6) + 1 + 1)).one) from rfl, Sept3.chib_neg1 n hpr w hw1 hw7, Sept4.ph7_one]

/-- **Septic residue criterion at every prime q with q⁶ = 7M + 1**: ψ(q⁻⁶) = (A p)^M in 𝔽_q[ζ₇], A = ∏_{i≤5} J(ψ^i, ψ). -/
theorem sept_recip_all (hpr : ∀ d, Dv d (2 * (7 * n + 6) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (7 * n + 6) + 1 + 1 + 1) (w : Zp (2 * (7 * n + 6) + 1 + 1)) (hw1 : w ≠ (ring (2 * (7 * n + 6) + 1 + 1)).one) (hw7 : (ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul ((ring (2 * (7 * n + 6) + 1 + 1)).mul w w) w) w) w) w) w = (ring (2 * (7 * n + 6) + 1 + 1)).one) (hq : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hQ : (nsm (ring (2 * (7 * n + 6) + 1 + 1)) ((k + 1 + 1) ^ 6) (ring (2 * (7 * n + 6) + 1 + 1)).one) ≠ (ring (2 * (7 * n + 6) + 1 + 1)).zero) (M : Nat) (hM : ((k + 1 + 1) ^ 6) = 7 * M + 1) :
    (Sept4.psi n (ring (k + 1)) w) (pw (ring (2 * (7 * n + 6) + 1 + 1)) (nsm (ring (2 * (7 * n + 6) + 1 + 1)) ((k + 1 + 1) ^ 6) (ring (2 * (7 * n + 6) + 1 + 1)).one) (2 * (7 * n + 6) + 1)) = pw (Cyclo7.cyc7 (ring (k + 1))) ((Cyclo7.cyc7 (ring (k + 1))).mul (CharSumGen.jpr (Cyclo7.cyc7 (ring (k + 1))) (2 * (7 * n + 6)) (Sept4.psi n (ring (k + 1)) w) 5) (CharSumGen.Pp (Cyclo7.cyc7 (ring (k + 1))) (2 * (7 * n + 6)))) M := by
  have h := CharSumGen.nth_recip_pow (Cyclo7.cyc7 (ring (k + 1))) (2 * (7 * n + 6)) hpr (Sept4.psi n (ring (k + 1)) w) (Sept4.psi_mul n (ring (k + 1)) hpr w hw1 hw7) (Sept4.psi_one n (ring (k + 1)) hpr w hw1 hw7) (Sept4.psi_zero n (ring (k + 1)) w)
    (Sept4.psi_sum n (ring (k + 1)) hpr w hw1 hw7) 5 (Sept4.psi_nt n (ring (k + 1)) hpr w hw1 hw7) (Sept4.psi_inv n (ring (k + 1)) hpr w hw1 hw7) k hq (charq7 k) 6
    (frob_fix6 n k hpr w hw1 hw7 M hM) hQ M hM
  rw [psi_iv_neg1 n k hpr w hw1 hw7] at h
  rw [show (Cyclo7.cyc7 (ring (k + 1))).mul (CharSumGen.jpr (Cyclo7.cyc7 (ring (k + 1))) (2 * (7 * n + 6)) (Sept4.psi n (ring (k + 1)) w) 5) (Cyclo7.cyc7 (ring (k + 1))).one = CharSumGen.jpr (Cyclo7.cyc7 (ring (k + 1))) (2 * (7 * n + 6)) (Sept4.psi n (ring (k + 1)) w) 5 by lib_ring] at h
  exact h

end Sept5

#print axioms Sept5.charq7
#print axioms Sept5.frob_fix6
#print axioms Sept5.psi_iv_neg1
#print axioms Sept5.sept_recip_all
