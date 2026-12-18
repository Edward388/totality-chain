/-
  ym/ObsLim — T45C-g5 step g5-8: the transfer-matrix gap for the truncation limit N → ∞ (ym/GapLimC.gap_lim) for an
  abstract time-indexed observable O (hypotheses of ym/ObsCenD at every order, |O t| ≤ 1) whose connected
  correlation clusters with constant B_c u^{2ᵏ} + ε for every ε > 0:
      RNonneg ( r (conn(O a, O b) + 2E′) + e − (conn(O a, O (b − st)) + 2E′) )   (chain step st),
  conn = ⟨F G⟩_N − ⟨F⟩_N ⟨G⟩_N (ym/GapRnn.conn), i.e. ⟨θF, T F⟩ ≤ r ⟨θF, F⟩ + e up to 2E′ in the limit.
    gap_rnnO   the eventual gap inequality of O ⇒ RNonneg of the difference
    gap_limO   the gap for the limits
  Lean 4 core only, no axioms.
-/
import ym.ObsClose
import ym.GapRnn

namespace ObsLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum GapNormN ThetaDep LatVars

/-- **the eventual gap inequality of O for the limits** -/
theorem gap_rnnO (G : GG) (h : MP → Q) (K : Nat) (β : Q) (O : Nat → MP) (a t0 t1 : Nat) (E' r e : Q)
    (hev : ∃ N0, ∀ j, ∀ Nn, Nn = N0 + j →
      ZNG G h (K + 1) β (mpC oneQ) Nn ≠ ratR.zero ∧
      ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a t0))
          (ratR.add E' E'))
        (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn))
          (ObsCenD.GcO G h K β Nn O a t1)) (ratR.add E' E'))) e)) :
    RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (ratR.add (GapRnn.conn G h (K + 1) β (O a) (O t1) N)
        (ratR.add E' E'))) e)
      (ratR.neg (ratR.add (GapRnn.conn G h (K + 1) β (O a) (O t0) N) (ratR.add E' E')))) := by
  obtain ⟨N0, hN0⟩ := hev
  refine GapRnn.rnn_eventual _ N0 (fun j => ?_)
  obtain ⟨hz, g⟩ := hN0 j (N0 + j) rfl
  unfold ObsCenD.GcO at g
  rw [GapRnn.i3_gam _ _ _ _ hz, GapRnn.i3_gam _ _ _ _ hz] at g
  have d := TMZ.nn_sub_of_le ratR ratO _ _ g
  exact d

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the transfer-matrix gap of an abstract clustering observable for the truncation limit** -/
theorem gap_limO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP' : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratPos.nn β) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ N a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ N s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ N t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0 : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (mf : Nat → Q) (ms : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hmsN : ∀ N, ratO.le ms (mf N))
    (Bc u : Q) (hBc : ratO.le ratR.zero Bc) (hu0 : ratO.le ratR.zero u)
    (hclA : ∀ ε, ratO.le ratR.zero ε → ε ≠ ratR.zero → ∃ N1, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j))))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j)))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j)))))))
    (c τc : Q) (hc' : ratPos.nn c) (hc0 : c ≠ ratR.zero) (hτc : ratPos.nn τc) (hτc0 : τc ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τc) (LinkIntegral.pwR ratR ms (WilsonMatch.plaqL (K + 1)).length))
    (r e : Q) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e) (he0 : e ≠ ratR.zero) (he1 : ratO.le e ratR.one)
    (hLg : ratO.le (ratR.mul r Bc) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1) :
    ∃ E', ratPos.nn E' ∧ E' ≠ ratR.zero ∧ ratO.le E' ratR.one ∧
    RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (ratR.add
        (GapRnn.conn G h (K + 1) β (O a) (O b) N) (ratR.add E' E'))) e)
      (ratR.neg (ratR.add (GapRnn.conn G h (K + 1) β (O a) (O (tm 0)) N) (ratR.add E' E')))) := by
  obtain ⟨E, hE, hE0, hE1, hev⟩ := ObsClose.gap_closeO G h hh hgrp hOX hN hB K hL0 P hP' β hβ O w hV hθ hBd hsym hsh hZ
    a b eab tm st h0 k htm mf ms hmε hms hmsN Bc u hBc hu0 hclA c τc hc' hc0 hτc hτc0 hcτ r e hr hur he he0 he1 hLg hj
  exact ⟨E, hE, hE0, hE1, gap_rnnO G h K β O a (tm 0) b E r e hev⟩

end

end ObsLim

#print axioms ObsLim.gap_rnnO
#print axioms ObsLim.gap_limO
