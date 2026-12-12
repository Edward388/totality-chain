/-
  lang/EisConjF — T49 (assembly tool): **lang/EisConj at ρ = ev_z on the corner field**.
  With F of characteristic q without zero divisors and z of order ℓ, ρ = evI_z is multiplicative and sends u to z
  (as in lang/EisFProd); so z^(S(σ_d α)) = (z^(S(α)))^(d^(ℓ−2)).
    conj_F, conj_back
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisConj
import lang.EisFProd
import lang.SymBack

namespace EisConjF

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

/-- **z^(S(σ_d α)) = (z^(S(α)))^(d^(ℓ−2))** at the corner field. -/
theorem conj_F (k' ms : Nat) (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z (ms + 1 + 1 + 1 + 1) = F.one) (hz1 : z ≠ F.one)
    (M : Nat) (d : Zp (ms + 1 + 1 + 1)) (hd : d ≠ (ring (ms + 1 + 1 + 1)).zero) (α : V Int (ms + 1 + 1 + 1 + 1))
    (hY : pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M)
        (ms + 1 + 1 + 1 + 1) = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one) :
    pw F z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F
          (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (CycGal.gsig LibInt.intR (ms + 1 + 1 + 1) d α)) M))
          (ms + 1 + 1 + 1))
      = pw F (pw F z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F
          (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
          (ms + 1 + 1 + 1))) (pw (ring (ms + 1 + 1 + 1)) d (ms + 1 + 1)).val := by
  have hs : CycChar.gs F z (ms + 1 + 1 + 1 + 1) = F.zero := CycEis.gs_zero F hF z hz1 (ms + 1 + 1 + 1 + 1) hz
  have hadd := FpEmb.emb_add F (k' + 1) hpF
  have hmul := FpEmb.emb_mul F (k' + 1) hpF
  have hone := FpEmb.emb_one F (k' + 1) hpF
  have hu := CycBase.evI_u (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul hone (ms + 1 + 1 + 1) z hz hs
  have hu1 : CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
      ≠ F.one := by
    rw [hu]
    exact hz1
  have h := EisConj.sym_conj (ring (k' + 1)) (ms + 1 + 1) gl hgl hℓ F
    (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z)
    (CycBase.evI_mul (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul (ms + 1 + 1 + 1) z hz hs)
    (CycBase.evI_one (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hone (ms + 1 + 1 + 1) z hz hs)
    hF h10 dec hu1 d hd α M hY
  rw [hu] at h
  exact h

/-- **back from a conjugate**: z^(S(σ_d α)) = z^K ⇒ z^(S(α)) = z^(K·d). -/
theorem conj_back (k' ms : Nat) (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z (ms + 1 + 1 + 1 + 1) = F.one) (hz1 : z ≠ F.one)
    (M : Nat) (d : Zp (ms + 1 + 1 + 1)) (hd : d ≠ (ring (ms + 1 + 1 + 1)).zero) (α : V Int (ms + 1 + 1 + 1 + 1))
    (hY : pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M)
        (ms + 1 + 1 + 1 + 1) = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one)
    (K : Nat) (h : pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F
          (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (CycGal.gsig LibInt.intR (ms + 1 + 1 + 1) d α)) M))
          (ms + 1 + 1 + 1)) = pw F z K) :
    pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F
          (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              α) M))
          (ms + 1 + 1 + 1)) = pw F z (K * d.val) := by
  rw [conj_F k' ms hℓ gl hgl F hF h10 dec hpF z hz hz1 M d hd α hY] at h
  exact SymBack.back F (ms + 1 + 1 + 1) z hz _ K _ d (SymB1.inv_ne (ms + 1 + 1) hℓ d hd) h

end EisConjF

#print axioms EisConjF.conj_F
#print axioms EisConjF.conj_back
