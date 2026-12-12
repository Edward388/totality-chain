/-
  lang/EisFqY — T49 (general ℓ): **φ_u(α)^M is an ℓ-th root of unity** in 𝔽_q[C_ℓ]/(N) whenever the norm of α is
  prime to q and q^e = ℓM + 1, so the hypothesis hY of lang/EisFqMul holds for every factor; with it the
  reciprocity for products of primary primes of norm p_i needs only the per-prime statements of lang/EisFq.
    q_inv        q · q^(ℓ−2) = 1 in 𝔽_ℓ
    y_ell_alpha  (φ_u(α)^M)^ℓ = 1
    eis_fq_prod  z^(Σ s(φ_u(Π α_i)^M)) = z^(Σ c_i) from the per-prime reciprocity alone
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.EisFqMul
import lib.RingTac
import lib.Semi

namespace EisFqY

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

/-- **q · q^(ℓ−2) = 1 in 𝔽_ℓ** (q ≢ 0 mod ℓ). -/
theorem q_inv (ms k' : Nat) (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero) :
    (ring (ms + 1 + 1 + 1)).mul (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
      (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
      = (ring (ms + 1 + 1 + 1)).one := by
  have hf := NthEis.fermat_unit (ms + 1 + 1) hℓ _ hc0
  have h2 : (ring (ms + 1 + 1 + 1)).mul (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
      (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
      = pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1 + 1) := by
    show _ = (ring (ms + 1 + 1 + 1)).mul (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
      (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
    lib_ring
  exact h2.trans hf

/-- **(φ_u(α)^M)^ℓ = 1** for N(α) = P prime to q and q^e = ℓM + 1. -/
theorem y_ell_alpha (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (ms : Nat)
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (P : Nat) (hp : nsm (ring (k' + 1)) P (ring (k' + 1)).one ≠ (ring (k' + 1)).zero)
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1)) (h' : Nat)
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) P (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (e M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1) :
    pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M)
        (ms + 1 + 1 + 1 + 1) = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one :=
  SymY.Y_ell (ms + 1 + 1 + 1) k' hq _ _ (q_inv ms k' hℓ hc0) rfl e (EisAlpha.q_order (ms + 1 + 1) (k' + 1 + 1) e M hqn) M hqn _
    (EisAlpha.unit_alpha k' hq (ms + 1 + 1) P hℓ hp α iv h' hNα)

/-- **Eisenstein's reciprocity at the primes of degree one above q, for products of elements of norm prime to q**:
    the per-prime statements z^(Σ s(φ_u(α_i)^M)) = z^(c_i) give z^(Σ s(φ_u(Π α_i)^M)) = z^(Σ c_i). -/
theorem eis_fq_prod (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (ms : Nat)
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (z : Zp (k' + 1)) (hz : pw (ring (k' + 1)) z (ms + 1 + 1 + 1 + 1) = (ring (k' + 1)).one) (hz1 : z ≠ (ring (k' + 1)).one)
    (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1)) (h' : Nat)
    (e M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (P c : V Int (ms + 1 + 1 + 1 + 1) → Nat) (αs : List (V Int (ms + 1 + 1 + 1 + 1)))
    (hp : ∀ a, a ∈ αs → nsm (ring (k' + 1)) (P a) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero)
    (hN : ∀ a, a ∈ αs → ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) a
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (P a) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (hrec : ∀ a, a ∈ αs → pw (ring (k' + 1)) z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z)
          (EisFq.decZ (k' + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M))
          (ms + 1 + 1 + 1))
        = pw (ring (k' + 1)) z (c a)) :
    pw (ring (k' + 1)) z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z)
          (EisFq.decZ (k' + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (EisAlphaMul.prodV (ms + 1 + 1) αs)) M))
          (ms + 1 + 1 + 1))
      = pw (ring (k' + 1)) z ((αs.map c).foldr (· + ·) 0) :=
  EisFqMul.eis_fq_mul k' hq ms hℓ gl hgl z hz hz1 M c αs
    (fun a ha => y_ell_alpha k' hq ms hℓ hc0 (P a) (hp a ha) a iv h' (hN a ha) e M hqn) hrec

end EisFqY

#print axioms EisFqY.q_inv
#print axioms EisFqY.y_ell_alpha
#print axioms EisFqY.eis_fq_prod
