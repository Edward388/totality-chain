/-
  lang/Euc5SqF — T49 (ℓ = 5, primes of degree > 1 and units): **lang/Euc5Sq and lang/Euc5PUnit at ρ = ev_z on the corner field**.
  If σ₄(x²) = x² then the computed symbol of x at the corner field is trivial: z^(S(x)) = z^0.
    sq_F, unit_F
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Euc5Sq
import lang.EisFProd
import lang.Euc5PUnit

namespace Euc5SqF

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev

/-- **z^(S(x)) = z^0** for x with real square, at the corner field. -/
theorem sq_F (k' : Nat) (gl : Zp 4) (hgl : OrdMul.Ord (ring 4) gl 4)
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z 5 = F.one) (hz1 : z ≠ F.one) (M : Nat)
    (x : Int × Int × Int × Int) (hx : Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul x x) = (Cyclo5.cyc5 LibInt.intR).mul x x)
    (hY : pw (CycRing.cyc (ring (k' + 1)) 4) (pw (CycRing.cyc (ring (k' + 1)) 4)
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M) 5 = (CycRing.cyc (ring (k' + 1)) 4).one) :
    pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M)) 4)
      = pw F z 0 := by
  have hs : CycChar.gs F z 5 = F.zero := CycEis.gs_zero F hF z hz1 5 hz
  have hadd := FpEmb.emb_add F (k' + 1) hpF
  have hmul := FpEmb.emb_mul F (k' + 1) hpF
  have hone := FpEmb.emb_one F (k' + 1) hpF
  have hu := CycBase.evI_u (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul hone 4 z hz hs
  have hu1 : CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z (CycUnit.u (ring (k' + 1)) 4) ≠ F.one := by
    rw [hu]
    exact hz1
  have h := Euc5Sq.rho_sq5 (ring (k' + 1)) gl hgl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z)
    (CycBase.evI_mul (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul 4 z hz hs)
    (CycBase.evI_one (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hone 4 z hz hs)
    hF h10 dec hu1 x hx M hY
  rw [hu] at h
  exact h

/-- **z^(S(x)) = z^0** for a primary unit x, at the corner field. -/
theorem unit_F (k' : Nat) (gl : Zp 4) (hgl : OrdMul.Ord (ring 4) gl 4)
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z 5 = F.one) (hz1 : z ≠ F.one) (M : Nat)
    (x : Int × Int × Int × Int) (hN : Euc5Bal.Nq x = 1) (hP : PrimAlpha1.Prim 3 (lift x))
    (hY : pw (CycRing.cyc (ring (k' + 1)) 4) (pw (CycRing.cyc (ring (k' + 1)) 4)
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M) 5 = (CycRing.cyc (ring (k' + 1)) 4).one) :
    pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M)) 4)
      = pw F z 0 := by
  have hs : CycChar.gs F z 5 = F.zero := CycEis.gs_zero F hF z hz1 5 hz
  have hadd := FpEmb.emb_add F (k' + 1) hpF
  have hmul := FpEmb.emb_mul F (k' + 1) hpF
  have hone := FpEmb.emb_one F (k' + 1) hpF
  have hu := CycBase.evI_u (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul hone 4 z hz hs
  have hu1 : CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z (CycUnit.u (ring (k' + 1)) 4) ≠ F.one := by
    rw [hu]
    exact hz1
  have h := Euc5PUnit.prim_unit_sym (ring (k' + 1)) gl hgl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z)
    (CycBase.evI_mul (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hmul 4 z hz hs)
    (CycBase.evI_one (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) hadd hone 4 z hz hs)
    hF h10 dec hu1 x hN hP M hY
  rw [hu] at h
  exact h

end Euc5SqF

#print axioms Euc5SqF.sq_F
#print axioms Euc5SqF.unit_F
