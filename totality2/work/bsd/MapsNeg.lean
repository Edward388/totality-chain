/-
  bsd/MapsNeg.lean — BSD goal T39F-E1d-3 (P + (-P) = O at affine points): over K = Q[t]/(g), NF g, for a curve with
  nonzero discriminant and an affine point P = [x : u : 1] of E(K), the cover cov E sends (P, -P),
  -P = [x : -u - a1 x - a3 : 1], to O: when s = 2u + a1 x + a3 is nonzero by bsd/MapsOpp.maps_opp; when s = 0 the
  point has order two, -P = P, and bsd/DiscK.maps_tors' applies.
    neg_s         -u - a1 x - a3 = u - s
    maps_neg_aff  the statement
  Lean 4 core plus bsd/MapsOpp, bsd/DiscK. Proofs by hand.
-/
import bsd.MapsOpp
import bsd.DiscK

namespace MapsNeg
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **-u - a1 x - a3 = u - s.** -/
theorem neg_s (E : WCurve) (x u : Kt g) :
    MapsOpp.negY g n hg hg1 E x u = CRing.add KR u (CRing.neg KR (Diag9K.sK g n hg hg1 E x u)) := by
  unfold MapsOpp.negY Diag9K.sK
  lib_ring

/-- **The cover sends (P, -P) to O for every affine point P of E(K).** -/
theorem maps_neg_aff (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x u : Kt g)
    (hc : evalK g (eqE E) [x.1, u.1, kone g] = []) :
    MapsTo g (MapsAtO.cov E) (MapsOpp.oxs g n hg hg1 E x u) (OK g) := by
  cases hs : (Diag9K.sK g n hg hg1 E x u).1 with
  | cons a l =>
    refine MapsOpp.maps_opp g n hg hg1 hnf hone E x u hc ?_
    intro h
    have h' : (Diag9K.sK g n hg hg1 E x u).1 = [] := h
    rw [hs] at h'
    exact nomatch h'
  | nil =>
    have hz : Diag9K.sK g n hg hg1 E x u = CRing.zero KR := Subtype.ext hs
    have hv : MapsOpp.negY g n hg hg1 E x u = u := by
      rw [neg_s, hz]
      lib_ring
    show MapsTo g (MapsAtO.cov E) ([x, u, CRing.one KR, x, MapsOpp.negY g n hg hg1 E x u, CRing.one KR].map Subtype.val)
      (OK g)
    rw [hv]
    exact DiscK.maps_tors' g n hg hg1 hnf hone E hd x u hc hs

end

end MapsNeg

#print axioms MapsNeg.neg_s
#print axioms MapsNeg.maps_neg_aff
