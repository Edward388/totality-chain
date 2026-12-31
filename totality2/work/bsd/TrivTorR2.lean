/-
  bsd/TrivTorR2.lean — BSD goal T39F-E1 (existence of a torsor, revised statement): the trivial torsor of an
  elliptic curve E over Q (the curve itself, with the chord-tangent cover MapsAtO.cov E as action) satisfies every
  clause of IsTorsorR2 (stmt/bsdf/ShaR2). So the quantifier "forall T, IsTorsorR2 E T -> LocTriv T -> ..." of
  ShaCountR2 is not empty, and the count s of T39fullR3 is at least 1 for the class of the trivial torsor.
    tup_len      every tuple of the cover has three entries
    maps_r       a map value that is a point of C(K) has canonical entries (MapsTo -> MapsToR)
    triv_torsor  IsTorsorR2 E (trivT E) for every E with disc E /= 0
  The clauses come from: homog_E (the equation), CovDeg.cov_deg (bidegree), TrivTor.pt_over_nf (a point over the
  number field Q(sqrt 2)), TrivAct.act_one (clause 1), TrivUnit.act_unit (clause 2), WAssocPf.clause3_w
  (clause 3, associativity, through window 1's assoc_full), TrivT45.trans4 and free5 (clauses 4 and 5).
  For each number field g the monic data n, hg, hg1 come from KCRing.nf_monic and 1 /= 0 from MapsIn1.one_ne.
  Lean 4 core plus these modules. Proofs by hand.
-/
import bsd.WAssocPf
import bsd.TrivT45
import bsd.TrivUnit
import bsd.TrivTor
import bsd.CovDeg
import bsd.PtProp
import stmt.bsdf.ShaR2

namespace TrivTorR2
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

/-- **Every tuple of the cover has three entries.** -/
theorem tup_len (E : WCurve) : ∀ tup, tup ∈ MapsAtO.cov E → tup.length = 2 + 1 :=
  MapsAtO.mem2 (fun (tup : List IPoly) => tup.length = 2 + 1) _ _ rfl rfl

/-- **A map value that is a point of C(K) gives MapsToR.** -/
theorem maps_r (g : QP) (cov : List (List IPoly)) (xs w : List QP) (eqs : List IPoly) (hw : PtX g 2 eqs w)
    (hm : MapsTo g cov xs w) : MapsToR g cov xs w :=
  ⟨hw.1.2.1, hm⟩

/-- **The trivial torsor is a torsor (IsTorsorR2).** -/
theorem triv_torsor (E : WCurve) (hd : disc E ≠ 0) : IsTorsorR2 E (TrivAct.trivT E) := by
  refine ⟨?_, ?_, TrivTor.pt_over_nf E, ?_⟩
  · intro e he
    cases he with
    | head _ => exact ⟨3, PtProp.homog_E E⟩
    | tail _ h => exact nomatch h
  · intro tup ht
    have ⟨d1, d2, hb, _⟩ := CovDeg.cov_deg E tup ht
    exact ⟨tup_len E tup ht, d1, d2, hb⟩
  · intro g hnf
    have ⟨n, hg, hg1⟩ := nf_monic g hnf
    have hone : kone g ≠ [] := MapsIn1.one_ne g hnf
    refine ⟨?_, ?_, WAssocPf.clause3_w g n hg hg1 hnf hone E hd, TrivT45.trans4 g n hg hg1 hnf hone E hd,
      TrivT45.free5 g n hg hg1 hnf hone E hd⟩
    · intro P c hP hc
      have ⟨w, hw, hm⟩ := TrivAct.act_one g n hg hg1 hnf hone E hd P c hP hc
      exact ⟨w, hw, maps_r g _ _ w _ hw hm⟩
    · intro c hc
      exact maps_r g _ _ c _ hc (TrivUnit.act_unit g n hg hg1 hnf hone E c hc)

end TrivTorR2

#print axioms TrivTorR2.tup_len
#print axioms TrivTorR2.maps_r
#print axioms TrivTorR2.triv_torsor
