/-
  ym/GapLimC — T45C-g5 step 8: the strong-coupling transfer-matrix gap for the truncation limit N → ∞, with all
  auxiliary constants chosen.  Combining ym/GapClose (the normalised gap at all large orders, some 0 < E′ ≤ 1) with
  ym/GapRnn (normalised centred correlation = connected correlation of latSeqG; an inequality at all large N is
  RNonneg of the difference):
      RNonneg ( r (conn_a(b) + 2E′) + e − (conn_a(b − 1) + 2E′) ),
  conn_a(t) = ⟨w_a w_t⟩_N − ⟨w_a⟩_N ⟨w_t⟩_N for the time-like plaquettes w at times a, t (b the mirror time of a),
  i.e. ⟨θF, T F⟩ ≤ r ⟨θF, F⟩ + e up to 2E′ in the limit (the limits exist by ym/LatSeqCauchy).
    gap_lim   the gap for the limits
  Lean 4 core only, no axioms.
-/
import ym.GapClose
import ym.GapRnn

namespace GapLimC

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum GapNormN

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the strong-coupling transfer-matrix gap for the truncation limit** -/
theorem gap_lim (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP' : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratPos.nn β) (c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0)
    (h1 : c1 < 2 * (K + 1)) (h2' : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1))
    (hdc : ∀ t, (site (K + 1) t c1 c2 c3).sh (K + 1) ν = site (K + 1) t d1 d2 d3)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k Dd : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j) (eD : a + Dd = tm (k + 1))
    (hD1 : 2 * (ee k + 1) + 2 < Dd) (hD2 : Dd + (2 * (ee k + 1) + 2) < 2 * (K + 1))
    (mf κf : Nat → Q) (u x y ms κs : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm1 : ∀ N, ratO.le (mf N) ratR.one) (hκ1 : ∀ N, ratO.le ratR.one (κf N)) (hκm : ∀ N, ratR.mul (κf N) (mf N) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hms0 : ms ≠ ratR.zero) (hmsN : ∀ N, ratO.le ms (mf N)) (hκs : ∀ N, ratO.le (κf N) κs)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsm : ∀ N, ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul (κf N) (κf N)) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (c τc : Q) (hc' : ratPos.nn c) (hc0 : c ≠ ratR.zero) (hτc : ratPos.nn τc) (hτc0 : τc ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τc) (LinkIntegral.pwR ratR ms (WilsonMatch.plaqL (K + 1)).length))
    (r e : Q) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e) (he0 : e ≠ ratR.zero) (he1 : ratO.le e ratR.one)
    (hLg : ratO.le (ratR.mul r (GapFix.Bc κs y)) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1) :
    ∃ E', ratPos.nn E' ∧ E' ≠ ratR.zero ∧ ratO.le E' ratR.one ∧
    RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (ratR.add
        (GapRnn.conn G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) (wT G.N (K + 1) b c1 c2 c3 ν.idx d1 d2 d3) N) (ratR.add E' E'))) e)
      (ratR.neg (ratR.add (GapRnn.conn G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) (wT G.N (K + 1) (tm 0) c1 c2 c3 ν.idx d1 d2 d3) N) (ratR.add E' E')))) := by
  obtain ⟨E, hE, hE0, hE1, hev⟩ := GapClose.gap_close G h hh hgrp hOX hN hB K hL0 P hP' β hβ c1 c2 c3 d1 d2 d3 ν hν h1 h2' h3 k1 k2 k3 hdc a b eab tm h0 k Dd htm eD hD1 hD2 mf κf u x y ms κs hmε hm1 hκ1 hκm hms hms0 hmsN hκs hu0 hu1 hx hy hsm hxy c τc hc' hc0 hτc hτc0 hcτ r e hr hur he he0 he1 hLg hj
  exact ⟨E, hE, hE0, hE1, GapRnn.gap_rnn G h K β c1 c2 c3 ν.idx d1 d2 d3 a (tm 0) b E r e hev⟩

end

end GapLimC

#print axioms GapLimC.gap_lim
