/-
  lang/CycStick — T49/T53 (general ℓ): **Stickelberger's divisibility for the Jacobi sum J(χ, χ) ∈ ℤ[C_ℓ]**.
  p − 1 = ℓn, w = g^n (order ℓ in 𝔽_p), ι_t = φ_(w^t) : ℤ[C_ℓ] → 𝔽_p (σ ↦ w^t, the prime P_t above p):
    psi_red      ψ_(w^t)(x) = x^(tn)       (the character reduced at P_t)
    jac_red      ι_t(J(χ, χ)) = Σ_x x^(tn) (1 − x)^(tn)
    cyc_stick_lt 2t + 1 ≤ ℓ ⇒ ι_t(J(χ, χ)) = 0       (P_t | J)
    cyc_stick_gt 2t > ℓ ⇒ ι_t(J(χ, χ)) ≠ 0           (P_t ∤ J)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycEis
import lang.StickL

namespace CycStick

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

variable (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hpr hg in
/-- **ψ_((g^n)^t)(x) = x^(tn)**. -/
theorem psi_red (n t : Nat) (hnt : 1 ≤ t * n) (x : Zp (j + 1 + 1)) :
    CycChar.psi (j + 1) g (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t) x =
      pw (ring (j + 1 + 1)) x (t * n) := by
  unfold CycChar.psi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, hx]
    cases e : t * n with
    | zero => rw [e] at hnt; exact absurd hnt (fun h => nomatch h)
    | succ r => exact (GroupRingFrob.pw_zero_succ' (ring (j + 1 + 1)) r).symm
  · rw [ite_neg' _ _ hx]
    have hs := (DLogF.dlog_spec (j + 1) hpr g hg x hx).1
    calc pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t) (DLogF.dlog (j + 1) g x)
        = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (DLogF.dlog (j + 1) g x)) (n * t) := by
          rw [TwoPower.pwpow (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t (DLogF.dlog (j + 1) g x),
            TwoPower.pwpow (ring (j + 1 + 1)) g n (t * DLogF.dlog (j + 1) g x),
            TwoPower.pwpow (ring (j + 1 + 1)) g (DLogF.dlog (j + 1) g x) (n * t),
            show n * (t * DLogF.dlog (j + 1) g x) = DLogF.dlog (j + 1) g x * (n * t) by lib_nat]
      _ = pw (ring (j + 1 + 1)) x (t * n) := by rw [hs, show n * t = t * n by lib_nat]

include hpr hg in
/-- **ι_t(J(χ, χ)) = Σ_x x^(tn) (1 − x)^(tn)**. -/
theorem jac_red (k n t : Nat) (hz : pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t) (k + 1 + 1) = (ring (j + 1 + 1)).one)
    (hnt : 1 ≤ t * n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t)
        (J2 (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (CycPrim.chi (k + 1) j g)) =
      sumK (ring (j + 1 + 1)) (fun x => (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x (t * n))
        (pw (ring (j + 1 + 1)) ((ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one) (t * n)))
        (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) := by
  rw [JprHom.j2_map (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ j
    (CycEis.phz_add (ring (j + 1 + 1)) (k + 1) _) (CycEis.phz_zero (ring (j + 1 + 1)) (k + 1) _)
    (CycEis.phz_mul (ring (j + 1 + 1)) (k + 1) _ hz)]
  exact sumK_ext (ring (j + 1 + 1)) _ _ (fun x => by
    show (ring (j + 1 + 1)).mul (CycEis.phz (ring (j + 1 + 1)) (k + 1) _ (CycPrim.chi (k + 1) j g x))
        (CycEis.phz (ring (j + 1 + 1)) (k + 1) _ (CycPrim.chi (k + 1) j g ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg x)))) = _
    rw [CycEis.phz_chi (ring (j + 1 + 1)) j g hpr hg (k + 1) _ hz, CycEis.phz_chi (ring (j + 1 + 1)) j g hpr hg (k + 1) _ hz,
      psi_red j g hpr hg n t hnt, psi_red j g hpr hg n t hnt,
      show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg x) =
        (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one by lib_ring]) _

include hg in
/-- (g^n)^t has order dividing ℓ when p − 1 = ℓn. -/
theorem z_ell (k n t : Nat) (hN : j + 1 + 1 = (k + 2) * n) :
    pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t) (k + 1 + 1) = (ring (j + 1 + 1)).one := by
  rw [StickHom.pw_swap (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t (k + 1 + 1), TwoPower.pwpow (ring (j + 1 + 1)) g n (k + 1 + 1),
    show n * (k + 1 + 1) = j + 1 + 1 by rw [hN]; lib_nat, hg.1]
  exact NthEis.pw_one (ring (j + 1 + 1)) t

include hpr hg in
/-- **Stickelberger, divisibility**: 2t + 1 ≤ ℓ ⇒ P_t | J(χ, χ). -/
theorem cyc_stick_lt (k n t : Nat) (hN : j + 1 + 1 = (k + 2) * n) (ht : 2 * t + 1 ≤ k + 2) (h1 : 1 ≤ t) (hn : 1 ≤ n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) t)
        (J2 (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (CycPrim.chi (k + 1) j g)) = (ring (j + 1 + 1)).zero := by
  rw [jac_red j g hpr hg k n t (z_ell j g hg k n t hN)
    (Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one t).symm) (Nat.mul_le_mul_left t hn)))]
  exact StickL.stick_lt (j + 1) hpr (k + 2) n t hN ht h1 hn

include hpr hg in
/-- **Stickelberger, non-divisibility**: ℓ = 2s + r, t = s + r (2t > ℓ) ⇒ P_t ∤ J(χ, χ). -/
theorem cyc_stick_gt (k n s r : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hℓ : k + 2 = 2 * s + r) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hn : 1 ≤ n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) (s + r))
        (J2 (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (CycPrim.chi (k + 1) j g)) ≠ (ring (j + 1 + 1)).zero := by
  intro h0
  have hsr : 1 ≤ (s + r) * n :=
    Nat.le_trans hr (Nat.le_trans (Nat.le_add_left r s)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (s + r)).symm) (Nat.mul_le_mul_left (s + r) hn)))
  rw [jac_red j g hpr hg k n (s + r) (z_ell j g hg k n (s + r) hN) hsr] at h0
  exact StickL.stick_gt (j + 1) hpr s r n (hN.trans (congrArg (· * n) hℓ)) hs hr hn h0

end CycStick

#print axioms CycStick.psi_red
#print axioms CycStick.jac_red
#print axioms CycStick.z_ell
#print axioms CycStick.cyc_stick_lt
#print axioms CycStick.cyc_stick_gt
