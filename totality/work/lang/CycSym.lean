/-
  lang/CycSym — T49 (every prime ℓ = k + 2, every prime q ≠ ℓ, p, any f with q^f ≡ 1 mod ℓ): **the n-th power residue
  criterion for A ∈ ℤ[C_ℓ] over E = 𝔽_q[C_ℓ]/(N)**, without removing p:
    cyc_recip_fq   ψ_u(q^(−f)) = (φ_u(A)·p)^M,   q^f = ℓM + 1.
  Composing with any ring map ρ : E → F (F the residue field of a prime 𝔮 | q, |F| = q^f) this is the classical first
  step of Eisenstein reciprocity, χ_p(q)^(−f) = (A/𝔮)_ℓ (p/𝔮)_ℓ, for the primary element A of CycPrim.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CycFq

namespace CycSym

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem cyc_recip_fq (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (k t : Nat) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 2) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (f : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ f = (k + 2) * M + 1) :
    CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1))
        (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one) (j + 1)) =
      pw (CycRing.cyc (ring (k' + 1)) (k + 1))
        ((CycRing.cyc (ring (k' + 1)) (k + 1)).mul
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (k + 1)) (k + 1) (CycUnit.u (ring (k' + 1)) (k + 1))
            (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k))
          (Pp (CycRing.cyc (ring (k' + 1)) (k + 1)) j)) M := by
  have hu := CycUnit.u_ell (ring (k' + 1)) (k + 1)
  have hw : pw (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (j + 1 + 1) =
      (CycRing.cyc (ring (k' + 1)) (k + 1)).one := by
    rw [hN, ← TwoPower.pwpow]
    rw [show pw (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (k + 2) =
      (CycRing.cyc (ring (k' + 1)) (k + 1)).one from hu]
    exact NthEis.pw_one _ _
  have hsum : ∀ c, c < k + 1 → CycChar.gs (CycRing.cyc (ring (k' + 1)) (k + 1))
      (pw (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (c + 1)) (k + 2) =
      (CycRing.cyc (ring (k' + 1)) (k + 1)).zero :=
    fun c hc => CycUnit.gs_u (ring (k' + 1)) k hℓ (c + 1) (CycFq.small_ne k c (Nat.succ_lt_succ hc))
  have hpsum : ∀ c, c < k + 1 → sumK (CycRing.cyc (ring (k' + 1)) (k + 1))
      (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1))
        (pw (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (c + 1))) (LL j) =
      (CycRing.cyc (ring (k' + 1)) (k + 1)).zero := fun c hc =>
    CycChar.sum_psi (j + 1) g _ hpr hg _ (k + 2) (t + 1) hN (hsum c hc)
  rw [EisBridge.aa_map (gring LibInt.intR (k + 1)) (CycRing.cyc (ring (k' + 1)) (k + 1))
    (CycEis.phz (CycRing.cyc (ring (k' + 1)) (k + 1)) (k + 1) (CycUnit.u (ring (k' + 1)) (k + 1)))
    (CycEis.phz_add _ (k + 1) _) (CycEis.phz_zero _ (k + 1) _) (CycEis.phz_mul _ (k + 1) _ hu) (CycEis.phz_one _ (k + 1) _) j
    (CycPrim.chi (k + 1) j g) _ (CycEis.phz_chi _ j g hpr hg (k + 1) _ hu) k]
  exact CharSumGen.nth_recip_pow (CycRing.cyc (ring (k' + 1)) (k + 1)) j hpr _
    (CycChar.psi_mul (j + 1) g _ hpr hg _ hw) (CycChar.psi_one (j + 1) g _ hpr hg _) (CycChar.psi_zero (j + 1) g _ _)
    (by
      have h0 := hpsum 0 (Nat.zero_lt_succ k)
      rw [show pw (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (0 + 1) = CycUnit.u (ring (k' + 1)) (k + 1) by
        show (CycRing.cyc (ring (k' + 1)) (k + 1)).mul (CycRing.cyc (ring (k' + 1)) (k + 1)).one _ = _; lib_ring] at h0
      exact h0)
    k
    (fun i hi => (sumK_ext _ _ _ (fun a => CycChar.psi_pow (j + 1) g _ _ a (i + 1)) (LL j)).trans
      (hpsum (i + 1) (Nat.succ_lt_succ hi)))
    (CycEis.psi_inv _ j g hpr hg k t hN _ hu)
    k' hq (CycUnit.cyc_char (ring (k' + 1)) (k + 1) (k' + 1 + 1) (ZMod.char_p (k' + 1))) f
    (fun a => by rw [hqn]; exact CycEis.psi_fix _ j g k _ hu M a) hQ M hqn

end CycSym

#print axioms CycSym.cyc_recip_fq
