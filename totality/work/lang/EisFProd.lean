/-
  lang/EisFProd — T49: **reciprocity for products in any target field**. For F without zero divisors of
  characteristic q and z ∈ F of order ℓ (e.g. the corner field of lang/EisFqAll, any residue degree), the computed
  symbols at ρ_z = evI add under products: if each factor α_i satisfies z^(Σ s(φ_u(α_i)^M)) = z^(c_i) and
  φ_u(α_i)^M is an ℓ-th root of unity (lang/EisFqY.y_ell_alpha when N(α_i) is prime to q), then
  z^(Σ s(φ_u(Π α_i)^M)) = z^(Σ c_i). (lang/EisFqMul is the case F = 𝔽_q.)
    eis_F_prod
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisFqF
import lang.EisFqMul

namespace EisFProd

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

/-- **Products, in any target field.** -/
theorem eis_F_prod (k' : Nat) (ms : Nat)
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z (ms + 1 + 1 + 1 + 1) = F.one) (hz1 : z ≠ F.one)
    (M : Nat) (c : V Int (ms + 1 + 1 + 1 + 1) → Nat) (αs : List (V Int (ms + 1 + 1 + 1 + 1)))
    (hY : ∀ a, a ∈ αs → pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M)
        (ms + 1 + 1 + 1 + 1) = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one)
    (hrec : ∀ a, a ∈ αs → pw F z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F
          (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M))
          (ms + 1 + 1 + 1))
        = pw F z (c a)) :
    pw F z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F
          (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (EisAlphaMul.prodV (ms + 1 + 1) αs)) M))
          (ms + 1 + 1 + 1))
      = pw F z ((αs.map c).foldr (· + ·) 0) := by
  have hs : CycChar.gs F z (ms + 1 + 1 + 1 + 1) = F.zero := CycEis.gs_zero F hF z hz1 (ms + 1 + 1 + 1 + 1) hz
  have hadd := FpEmb.emb_add F (k' + 1) hpF
  have hmul := FpEmb.emb_mul F (k' + 1) hpF
  have hone := FpEmb.emb_one F (k' + 1) hpF
  have hu := CycBase.evI_u (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul hone (ms + 1 + 1 + 1) z hz hs
  have hu1 : CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
      ≠ F.one := by
    rw [hu]
    exact hz1
  rw [EisFqMul.phz_prodV (ring (k' + 1)) (ms + 1 + 1) M αs]
  have h := EisFqMul.rho_sum_list (ring (k' + 1)) (ms + 1 + 1) gl hgl.1 F
    (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z)
    (CycBase.evI_mul (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul (ms + 1 + 1 + 1) z hz hs)
    (CycBase.evI_one (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hone (ms + 1 + 1 + 1) z hz hs)
    hF h10 dec hℓ hu1
    (fun a => pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M)
    c αs hY (fun a ha => by rw [hu]; exact hrec a ha)
  rw [hu] at h
  exact h

end EisFProd

#print axioms EisFProd.eis_F_prod
