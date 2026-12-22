/-
  ym/BoxGap — T45C-g5 step g5-9b assembled for the plaquette: with fixed strong-coupling data, a fixed time a ≥ 2, a
  fixed time step st and a fixed plaquette, for every slack e ∈ (0, 1] the gap inequality of ym/FamWit
      r conn(O a, O b) + e ≥ conn(O a, O (b − st)),   b = 2K + 1 − a the mirror time,
  holds in the limit N → ∞ for every half size K + 1 beyond some K₀(e).  The number of doublings is chosen from e
  (BoxLim.choose_k; the clustering constant BcL 4 does not depend on the box), the positions from ym/BoxGeo.geo, the
  lower bound c on Z from m_s^{|plaquettes|}, and the shift 2E′ is dropped because r ≤ 1 (RnnEps.drop_E).  This is the
  hypothesis hgap of ym/BoxLim.gap_box, so the only input left for the slack-free gap in the box limit is the
  convergence of the correlations along the boxes.
    loop_cons, coords_cons, sites_cons, plaq_pos, links_pos   the box has a site, a plaquette, a link
    split_pos    every x > 0 is c + τ with c, τ > 0
    box_gap      **the gap inequality with slack e in all large boxes**
  Lean 4 core only, no axioms.
-/
import ym.GapVolE
import ym.FamWit
import ym.BoxGeo
import ym.BoxLim

namespace BoxGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep WilsonMatch

theorem loop_cons : ∀ (n a : Nat) (l : List Nat), ∃ x l', List.range.loop n (a :: l) = x :: l'
  | 0, a, l => ⟨a, l, rfl⟩
  | n + 1, a, l => loop_cons n n (a :: l)

theorem coords_cons (H : Nat) : ∃ x l, coords (H + 1) = x :: l := by
  obtain ⟨x, l, e⟩ := loop_cons (2 * H + 1) (2 * H + 1) []
  have e' : List.range (2 * (H + 1)) = x :: l := e
  unfold coords
  rw [e']
  exact ⟨_, _, rfl⟩

theorem sites_cons (H : Nat) : ∃ z l, sites (H + 1) = z :: l := by
  obtain ⟨x, l, e⟩ := coords_cons H
  unfold sites
  rw [e]
  exact ⟨_, _, rfl⟩

theorem plaq_pos (H : Nat) : ∃ P, (plaqL (H + 1)).length = P + 1 := by
  obtain ⟨z, l, e⟩ := sites_cons H
  unfold plaqL
  rw [e]
  exact ⟨_, rfl⟩

theorem pow_pos' (a : Nat) (h : 0 < a) : ∀ n, 0 < a ^ n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_le_mul (pow_pos' a h n) h

theorem links_pos (H : Nat) : 0 < nLinks (H + 1) :=
  Nat.mul_le_mul (pow_pos' (2 * (H + 1)) (Nat.mul_le_mul (Nat.succ_pos 1) (Nat.succ_pos H)) 4) (Nat.succ_pos 3)

/-- x = c + τ with c = τ = x/2 -/
theorem split_pos (x : Q) (h : qpos x) : ∃ c τ, qpos c ∧ qpos τ ∧ ratO.le (ratR.add c τ) x := by
  have p := LibCauchy.half_pos ratR ratPos ratOF h
  have a := LibCauchy.half_add ratR ratPos ratOF h
  exact ⟨_, _, p, p, by rw [a]; exact ratO.le_refl x⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the plaquette observable at time t in the box of half size K + 1 -/
def Ob (K c1 c2 c3 ν d1 d2 d3 t : Nat) : MP := FamObs.O G.N K (wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) t

include hh in
/-- **the gap inequality with slack e holds in every large box** -/
theorem box_gap (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (β : Q) (hβ : ratPos.nn β)
    (c1 c2 c3 ν d1 d2 d3 w : Nat) (h1 : c1 < w) (h2 : c2 < w) (h3 : c3 < w)
    (k1 : d1 < w) (k2 : d2 < w) (k3 : d3 < w) (hν : ν < 4) (a0 st : Nat)
    (mf κf : Nat → Q) (u x y ms κs : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm1 : ∀ N, ratO.le (mf N) ratR.one) (hκ1 : ∀ N, ratO.le ratR.one (κf N)) (hκm : ∀ N, ratR.mul (κf N) (mf N) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hms0 : ms ≠ ratR.zero) (hmsN : ∀ N, ratO.le ms (mf N)) (hκs : ∀ N, ratO.le (κf N) κs)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsm : ∀ N, ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul (κf N) (κf N)) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r))
    (hur : ratO.le (pwR ratR u st) (ratR.mul r r))
    (e : Q) (he : qpos e) (he1 : ratO.le e ratR.one) :
    ∃ K0 : Nat, ∀ K, K0 ≤ K → ∃ b s, (a0 + 2) + b + 1 = 2 * K + 2 ∧ s + st = b ∧
      RNonneg (fun N => ratR.add (ratR.add (ratR.mul r
          (GapRnn.conn G h (K + 1) β (Ob G K c1 c2 c3 ν d1 d2 d3 (a0 + 2)) (Ob G K c1 c2 c3 ν d1 d2 d3 b) N)) e)
        (ratR.neg (GapRnn.conn G h (K + 1) β (Ob G K c1 c2 c3 ν d1 d2 d3 (a0 + 2)) (Ob G K c1 c2 c3 ν d1 d2 d3 s) N))) := by
  obtain ⟨k, hk⟩ := BoxLim.choose_k (ratR.mul r (FamLim.BcL 4 κs y)) e he
  refine ⟨w + ((a0 + 2) + BoxGeo.sj st (k + 1) + 1 + 2), fun K hK => ?_⟩
  have hwK : w ≤ 2 * (K + 1) := Nat.le_trans (Nat.le_add_right w _) (Nat.le_trans hK
    (Nat.le.intro (k := K + 2) (by lib_nat)))
  have hK' : (a0 + 2) + BoxGeo.sj st (k + 1) + 1 + 2 ≤ K := Nat.le_trans (Nat.le_add_left _ w) hK
  obtain ⟨q, eq⟩ := LibNatSub.le_ex hK'
  obtain ⟨K', b, a', Dd, tm, eK, eab, h0', htm, ham, ha', ham', et, elo, hD1, hD2, hj⟩ := BoxGeo.geo a0 st 1 k q
  have eKK : K' = K := eK.trans eq.symm
  rw [eKK] at eab ham ham' et elo hD2 hj
  obtain ⟨P, hP⟩ := plaq_pos K
  have hZ : qpos (pwR ratR ms (plaqL (K + 1)).length) :=
    ⟨nn_of_eq (by unfold sub; lib_ring) (show ratPos.nn (sub ratR (pwR ratR ms (plaqL (K + 1)).length) ratR.zero) from
      GapVolE.pw_nn ratR ratO ms hms IntBox.one_nn' _),
      GapVolE.pw_ne ratR ratO ms hms hms0 IntBox.one_nn' HaarGenS.one_ne _⟩
  obtain ⟨c, τc, hc, hτ, hcτ⟩ := split_pos _ hZ
  have he0 : ratO.le ratR.zero e := nn_of_eq (by unfold sub; lib_ring) he.1
  obtain ⟨E, hE, _, _, g⟩ := FamWit.wit_lim G h hh hgrp hOX hN hB K (links_pos K) P hP β hβ c1 c2 c3 ν d1 d2 d3
    (Nat.lt_of_lt_of_le h1 hwK) (Nat.lt_of_lt_of_le h2 hwK) (Nat.lt_of_lt_of_le h3 hwK)
    (Nat.lt_of_lt_of_le k1 hwK) (Nat.lt_of_lt_of_le k2 hwK) (Nat.lt_of_lt_of_le k3 hwK) hν
    (a0 + 2) b eab tm st h0' k htm a' Dd ham ha' ham' et elo hD1 hD2 mf κf u x y ms κs hmε hm1 hκ1 hκm hms hms0 hmsN hκs
    hu0 hu1 hx hy hsm hxy c τc hc.1 hc.2 hτ.1 hτ.2 hcτ r e hr hur he0 he.2 he1 hk hj
  exact ⟨b, tm 0, eab, h0', RnnEps.drop_E _ _ r e E hE hr1 g⟩

end

end BoxGap

#print axioms BoxGap.coords_cons
#print axioms BoxGap.sites_cons
#print axioms BoxGap.plaq_pos
#print axioms BoxGap.links_pos
#print axioms BoxGap.split_pos
#print axioms BoxGap.box_gap
