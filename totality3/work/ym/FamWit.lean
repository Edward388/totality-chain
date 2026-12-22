/-
  ym/FamWit — T45C-g5 step g5-8 (non-vacuity of ym/FamLim): a time-like plaquette is a local observable in the
  sense of ym/FamLim.  The scaled plaquette w = wT at time 0 (ym/CSPlaq) lives on the four links
      (0, c, 0), (1, c, ν), (0, d, 0), (0, c, ν)        (d = c + ν),
  all at times ≤ 1 with coordinates in the box, and |w| ≤ 1 (ym/CSPlaq.bd_wT), so every hypothesis of FamLim on F₀
  holds with n = 4, m = 1.
    lmL_ok    a link matrix variable lies on its link (ym/LinkShift.LinkP)
    plaqLk    the four links of the plaquette
    wit_vars  wT at time 0 has its variables on the links of plaqLk
    wit_time  the links of plaqLk have times ≤ 1
    wit_box   their coordinates are in the box
    wit_lim   ym/FamLim.fam_lim for this F₀: the family gap of the plaquette, no hypothesis on F₀ left
  Lean 4 core only, no axioms.
-/
import ym.FamLim

namespace FamWit

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  ThetaDep LatVars LatPlaq LinkShift CSGap LinkIntegral Indep GapWilson TorusDeg SiteSum

/-- a link matrix variable lies on its link -/
theorem lmL_ok (N H : Nat) (P : Lnk → Prop) (t c1 c2 c3 μ : Nat) (hp : P (t, c1, c2, c3, μ)) (ht : t < 2 * H)
    (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4) :
    CMOK (LinkP N H P) N (LM N H t c1 c2 c3 μ) :=
  cm_var (LinkP N H P) N _ (fun r hr => ⟨t, c1, c2, c3, μ, r, hp, ht, h1, h2, h3, hμ, hr, rfl⟩)

/-- the four links of the time-like plaquette at time 0 -/
def plaqLk (c1 c2 c3 ν d1 d2 d3 : Nat) : List Lnk :=
  [(0, c1, c2, c3, 0), (1, c1, c2, c3, ν), (0, d1, d2, d3, 0), (0, c1, c2, c3, ν)]

/-- **the plaquette at time 0 lives on the links of plaqLk** -/
theorem wit_vars (N H c1 c2 c3 ν d1 d2 d3 : Nat) (hH : 1 < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν : ν < 4) :
    VarsIn (LinkP N H (shP (fun x => memL x (plaqLk c1 c2 c3 ν d1 d2 d3)) 0)) (wT N H 0 c1 c2 c3 ν d1 d2 d3) := by
  have h0 : 0 < 2 * H := Nat.lt_trans (Nat.succ_pos 0) hH
  have en : TorusSh.nxt H 0 = 1 := nxt_succ H 0 hH
  unfold wT
  refine vars_scale _ _ [] (fun _ hu => nomatch hu) _ ?_
  unfold WSplit.Tq
  rw [en]
  refine vars_reTr _ N _ (cm_plaq _ N _ _ _ _ ?_ ?_ ?_ ?_)
  · exact lmL_ok N H _ 0 c1 c2 c3 0 ⟨0, Or.inl rfl, rfl⟩ h0 h1 h2 h3 (by decide)
  · exact lmL_ok N H _ 1 c1 c2 c3 ν ⟨1, Or.inr (Or.inl rfl), rfl⟩ hH h1 h2 h3 hν
  · exact lmL_ok N H _ 0 d1 d2 d3 0 ⟨0, Or.inr (Or.inr (Or.inl rfl)), rfl⟩ h0 k1 k2 k3 (by decide)
  · exact lmL_ok N H _ 0 c1 c2 c3 ν ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩ h0 h1 h2 h3 hν

theorem wit_time (c1 c2 c3 ν d1 d2 d3 : Nat) : ∀ l, memL l (plaqLk c1 c2 c3 ν d1 d2 d3) → l.1 ≤ 1 := by
  intro l hl
  cases hl with
  | inl e => rw [e]; exact Nat.zero_le 1
  | inr hl =>
    cases hl with
    | inl e => rw [e]; exact Nat.le_refl 1
    | inr hl =>
      cases hl with
      | inl e => rw [e]; exact Nat.zero_le 1
      | inr hl =>
        cases hl with
        | inl e => rw [e]; exact Nat.zero_le 1
        | inr hl => exact False.elim hl

theorem wit_box (B c1 c2 c3 ν d1 d2 d3 : Nat) (h1 : c1 < B) (h2 : c2 < B) (h3 : c3 < B) (k1 : d1 < B) (k2 : d2 < B)
    (k3 : d3 < B) : ∀ l, memL l (plaqLk c1 c2 c3 ν d1 d2 d3) → l.2.1 < B ∧ l.2.2.1 < B ∧ l.2.2.2.1 < B := by
  intro l hl
  cases hl with
  | inl e => rw [e]; exact ⟨h1, h2, h3⟩
  | inr hl =>
    cases hl with
    | inl e => rw [e]; exact ⟨h1, h2, h3⟩
    | inr hl =>
      cases hl with
      | inl e => rw [e]; exact ⟨k1, k2, k3⟩
      | inr hl =>
        cases hl with
        | inl e => rw [e]; exact ⟨h1, h2, h3⟩
        | inr hl => exact False.elim hl

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the family gap with F₀ a time-like plaquette** (every F₀-hypothesis of ym/FamLim.fam_lim discharged) -/
theorem wit_lim (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP' : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratPos.nn β)
    (c1 c2 c3 ν d1 d2 d3 : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (k1 : d1 < 2 * (K + 1)) (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0' : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (a' Dd : Nat) (ham : a + 1 < K + 1) (ha' : 0 < a') (ham' : a' + 1 < K + 1)
    (et : a' + tm (k + 1) + 1 = 2 * K + 2) (elo : a + Dd + 1 + a' + 1 = 2 * (K + 1))
    (hD1 : 2 * (st * (ee k + 1)) + 2 + (1 + 1) < Dd) (hD2 : Dd + (1 + 1) + (2 * (st * (ee k + 1)) + 2) < 2 * (K + 1))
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
    (r e : Q) (hr : ratO.le ratR.zero r) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) (he : ratO.le ratR.zero e) (he0 : e ≠ ratR.zero)
    (he1 : ratO.le e ratR.one)
    (hLg : ratO.le (ratR.mul r (FamLim.BcL 4 κs y)) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + (1 + 1) < K + 1) :
    ∃ E', ratPos.nn E' ∧ E' ≠ ratR.zero ∧ ratO.le E' ratR.one ∧
    RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (ratR.add
        (GapRnn.conn G h (K + 1) β (FamObs.O G.N K (wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) a) (FamObs.O G.N K (wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) b) N) (ratR.add E' E'))) e)
      (ratR.neg (ratR.add (GapRnn.conn G h (K + 1) β (FamObs.O G.N K (wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) a) (FamObs.O G.N K (wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) (tm 0)) N)
        (ratR.add E' E')))) := by
  have hH : 1 < 2 * (K + 1) := Nat.le.intro (show 2 + 2 * K = 2 * (K + 1) by lib_nat)
  have h0 : 0 < 2 * (K + 1) := Nat.lt_trans (Nat.succ_pos 0) hH
  exact FamLim.fam_lim G h hh hgrp hOX hN hB K hL0 P hP' β hβ (wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) (0, c1, c2, c3, 0)
    [(1, c1, c2, c3, ν), (0, d1, d2, d3, 0), (0, c1, c2, c3, ν)] 1 (wit_time c1 c2 c3 ν d1 d2 d3)
    (wit_box _ c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3) (wit_vars G.N (K + 1) c1 c2 c3 ν d1 d2 d3 hH h1 h2 h3 k1 k2 k3 hν)
    (CSPlaq.bd_wT G h hh (K + 1) 0 c1 c2 c3 ν d1 d2 d3 hN h0 h1 h2 h3 k1 k2 k3 hν)
    a b eab tm st h0' k htm a' Dd ham ha' ham' et elo hD1 hD2 mf κf u x y ms κs hmε hm1 hκ1 hκm hms hms0 hmsN hκs
    hu0 hu1 hx hy hsm hxy c τc hc' hc0 hτc hτc0 hcτ r e hr hur he he0 he1 hLg hj

end

end FamWit

#print axioms FamWit.lmL_ok
#print axioms FamWit.wit_vars
#print axioms FamWit.wit_time
#print axioms FamWit.wit_box
#print axioms FamWit.wit_lim
