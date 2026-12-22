/-
  ym/GapInf — T45C-g5 step g5-9, conclusion for the plaquette: the slack-free mass-gap inequality in infinite volume, at
  strong coupling, for every gauge group with a Haar integral.  Let S(τ), S(τ, τ′) be the limits along the periodic
  boxes (ym/BoxConv.Slim) of the Wilson expectations of the time-like plaquette at the time τ and of the product of the
  plaquettes at the times τ, τ′, and
      C(τ, τ′) = S(τ, τ′) − S(τ) S(τ′).
  With a = a₀ + 2, its mirror time −1 − a, and the time −1 − a − st:
      r C(a, −1 − a) ≥ C(a, −1 − a − st),
  as Cauchy sequences of rationals, with no error term.  The constants do not depend on the box.
    conv_mul, conv_sub   limits of products and differences
    sPow_wT, ob_lo, ob_hi   the time-indexed observables of ym/FamObs are the plaquettes
    conv_one, conv_two   convergence of the two kinds of expectations
    conv_conn    convergence of the connected correlation
    gap_inf      **the gap inequality in infinite volume**
  Lean 4 core only, no axioms.
-/
import ym.LatQuad
import ym.BoxGap

namespace GapInf

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep WilsonMatch BoxLim BoxComp BoxConv LatQuad ThetaShiftP

theorem conv_sub (A B : Nat → RS) (S T : RS) (hA : Conv A S) (hB : Conv B T) :
    Conv (fun k N => ratR.add (A k N) (ratR.neg (B k N))) (fun N => ratR.add (S N) (ratR.neg (T N))) := fun e he => by
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ed := LibCauchy.half_add ratR ratPos ratOF he
  generalize LibCauchy.half ratR ratPos ratOF e = d at hd ed
  obtain ⟨K1, h1⟩ := hA d hd
  obtain ⟨K2, h2⟩ := hB d hd
  refine ⟨K1 + K2, fun k hk => ?_⟩
  obtain ⟨N1, g1⟩ := h1 k (Nat.le_trans (Nat.le_add_right _ _) hk)
  obtain ⟨N2, g2⟩ := h2 k (Nat.le_trans (Nat.le_add_left _ _) hk)
  refine ⟨N1 + N2, fun N hN => ?_⟩
  have t := LibCauchy.close_add ratR ratPos (g1 N (Nat.le_trans (Nat.le_add_right _ _) hN))
    (LibCauchy.close_neg ratR ratPos (g2 N (Nat.le_trans (Nat.le_add_left _ _) hN)))
  rw [ed] at t
  exact t

theorem conv_mul (A B : Nat → RS) (S T : RS) (hS : RCauchy S) (hT : RCauchy T) (hA : Conv A S) (hB : Conv B T) :
    Conv (fun k N => ratR.mul (A k N) (B k N)) (fun N => ratR.mul (S N) (T N)) := fun e he => by
  have h10 : ratR.one ≠ ratR.zero := HaarGenS.one_ne
  have p1 : qpos ratR.one := ⟨LibOF.nn_one ratR ratPos, h10⟩
  obtain ⟨BS, hBS, bS⟩ := LibCauchy.bounded ratR ratPos ratOF h10 hS
  obtain ⟨BT, hBT, bT⟩ := LibCauchy.bounded ratR ratPos ratOF h10 hT
  have hB1 : ratPos.nn (ratR.add ratR.one BT) := ratPos.nn_add _ _ p1.1 hBT
  obtain ⟨d, hd, hde⟩ := LibCauchy.scale ratR ratPos ratOF h10 he hBS hB1
  obtain ⟨K1, h1⟩ := hA d hd
  obtain ⟨K2, h2⟩ := hB d hd
  obtain ⟨K3, h3⟩ := hB ratR.one p1
  refine ⟨K1 + K2 + K3, fun k hk => ?_⟩
  have hk12 := Nat.le_trans (Nat.le_add_right _ _) hk
  obtain ⟨N1, g1⟩ := h1 k (Nat.le_trans (Nat.le_add_right _ _) hk12)
  obtain ⟨N2, g2⟩ := h2 k (Nat.le_trans (Nat.le_add_left _ _) hk12)
  obtain ⟨N3, g3⟩ := h3 k (Nat.le_trans (Nat.le_add_left _ _) hk)
  refine ⟨N1 + N2 + N3, fun N hN => ?_⟩
  have hN12 := Nat.le_trans (Nat.le_add_right _ _) hN
  have a1 := LibCauchy.close_symm ratR ratPos (g1 N (Nat.le_trans (Nat.le_add_right _ _) hN12))
  have a2 := LibCauchy.close_symm ratR ratPos (g2 N (Nat.le_trans (Nat.le_add_left _ _) hN12))
  have a3 := LibCauchy.close_tri ratR ratPos (g3 N (Nat.le_trans (Nat.le_add_left _ _) hN)) (bT N)
  have t := LibCauchy.close_prod ratR ratPos ratOF h10 (bS N) a3 a1 a2
  exact LibCauchy.close_symm ratR ratPos (LibCauchy.close_mono ratR ratPos hde t)

/-! ## the observables -/

section obs
variable (N K c1 c2 c3 ν d1 d2 d3 : Nat) (c : Cd (2 * (K + 1)) c1 c2 c3 ν d1 d2 d3)

include c in
/-- **the shifted plaquette** -/
theorem sPow_wT : ∀ t, t < 2 * K + 2 →
    PEq (sPow N K t (CSPlaq.wT N (K + 1) 0 c1 c2 c3 ν d1 d2 d3)) (CSPlaq.wT N (K + 1) t c1 c2 c3 ν d1 d2 d3)
  | 0, _ => fun _ => rfl
  | t + 1, ht => fun ρ => by
    have ih := sPow_wT t (Nat.lt_of_succ_lt ht)
    show evP ρ (subst (ZShift.sS N K) (sPow N K t (CSPlaq.wT N (K + 1) 0 c1 c2 c3 ν d1 d2 d3))) = _
    rw [ThetaVal.subst_peq _ _ _ ih ρ]
    unfold CSPlaq.wT
    rw [CSPlaq.sθ_scale _ _ _ ρ, WSplit.ev_scale, WSplit.ev_scale,
      PlaqShift.sS_Tq N K t (Nat.lt_of_succ_lt ht) c1 c2 c3 d1 d2 d3 ν c.h1 c.h2 c.h3 c.k1 c.k2 c.k3 c.hν ρ,
      ThetaShift.rho_succ (2 * K + 1) t (Nat.lt_of_succ_lt_succ ht)]

include c in
theorem ob_lo (hN : 0 < N) (t : Nat) (ht : t < K + 1) :
    PEq (FamObs.O N K (CSPlaq.wT N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) t)
      (GapWilson.wq N (tq (K + 1) t c1 c2 c3 ν d1 d2 d3)) := fun ρ => by
  have ht2 : t < 2 * K + 2 := Nat.lt_of_lt_of_le ht (Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat))
  rw [FamObs.O_lo N K _ t ht, sPow_wT N K c1 c2 c3 ν d1 d2 d3 c t ht2 ρ]
  exact ev_tq N hN (K + 1) t c1 c2 c3 ν d1 d2 d3 ρ

include c in
theorem ob_hi (hN : 0 < N) (hν0 : ν ≠ 0) (a b : Nat) (ha : a < K + 1) (e : a + b + 1 = 2 * K + 2) :
    PEq (FamObs.O N K (CSPlaq.wT N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) b)
      (GapWilson.wq N (tq (K + 1) (hi a (K + 1)) c1 c2 c3 ν d1 d2 d3)) := fun ρ => by
  have ha2 : a < 2 * K + 2 := Nat.lt_of_lt_of_le ha (Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat))
  have e2 : a + b + 1 = 2 * (K + 1) := e
  have eh : hi a (K + 1) = b := hi_uniq a (K + 1) b ((show b + (a + 1) = a + b + 1 by lib_nat).trans e2)
  rw [FamObs.O_hi N K _ a b ha e, eh, ThetaVal.subst_peq _ _ _ (sPow_wT N K c1 c2 c3 ν d1 d2 d3 c a ha2) ρ,
    CSPlaq.sθ_wT N (K + 1) a b ha e2 c1 c2 c3 d1 d2 d3 ν c.h1 c.h2 c.h3 c.k1 c.k2 c.k3 hν0 c.hν ρ]
  exact ev_tq N hN (K + 1) b c1 c2 c3 ν d1 d2 d3 ρ

end obs

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem lat_peq (H : Nat) (β : Q) (F F' : MP) (e : PEq F F') (N : Nat) : latSeqG G h H β F N = latSeqG G h H β F' N := by
  show qdiv (ZNG G h H β F N) _ = qdiv (ZNG G h H β F' N) _
  rw [PlaqShift.zng_peq G h hh H β F F' e N]

include hh in
theorem conn_peq (H : Nat) (β : Q) (A B A' B' : MP) (ea : PEq A A') (eb : PEq B B') (N : Nat) :
    GapRnn.conn G h H β A B N = GapRnn.conn G h H β A' B' N := by
  unfold GapRnn.conn
  rw [lat_peq G h hh H β _ _ (PlaqShift.peq_mul A A' B B' ea eb) N, lat_peq G h hh H β A A' ea N,
    lat_peq G h hh H β B B' eb N]

/-- the strong-coupling data, uniform in the truncation order -/
structure Sm (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) : Prop where
  sc : ∀ N, SC β N (mf N) (κf N) u x y
  hκs : ∀ N, ratO.le (κf N) κs
  hms : ratO.le ratR.zero ms
  hms0 : ms ≠ ratR.zero
  hmsN : ∀ N, ratO.le ms (mf N)
  h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))

theorem zpos (ms : Q) (h0 : ratO.le ratR.zero ms) (h1 : ms ≠ ratR.zero) (H : Nat) : ZPos ms H := by
  have hZ : qpos (pwR ratR ms (plaqL H).length) :=
    ⟨nn0 (GapVolE.pw_nn ratR ratO ms h0 IntBox.one_nn' _), GapVolE.pw_ne ratR ratO ms h0 h1 IntBox.one_nn' HaarGenS.one_ne _⟩
  obtain ⟨c, τ, hc, hτ, e⟩ := BoxGap.split_pos _ hZ
  exact ⟨c, τ, le0 hc.1, hc.2, hτ.1, hτ.2, e⟩

include hh in
/-- **convergence and the Cauchy property for a family of observables** -/
theorem conv_fam (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    {Ds : Nat} (h0 mo : Nat) (h00 : 0 < h0) (p : Nat → List Nat) (X : Nat → MP) (fam : Fam G h hh Ds h0 mo p X) :
    Conv (fun K => latSeqG G h (K + 1) β (X (K + 1))) (Slim G h hh β h0 X) ∧ RCauchy (Slim G h hh β h0 X) := by
  have pos : ∀ H, h0 ≤ H → ∃ K, H = K + 1 := fun H hH => by
    cases H with
    | zero => exact absurd (Nat.lt_of_lt_of_le h00 hH) (Nat.lt_irrefl 0)
    | succ K => exact ⟨K, rfl⟩
  have hL : ∀ H, h0 ≤ H → 0 < nLinks H := fun H hH => by
    obtain ⟨K, e⟩ := pos H hH
    rw [e]
    exact BoxGap.links_pos K
  have hP : ∀ H, h0 ≤ H → ∃ P, (plaqL H).length = P + 1 := fun H hH => by
    obtain ⟨K, e⟩ := pos H hH
    rw [e]
    exact BoxGap.plaq_pos K
  have hZ := fun H => zpos ms sm.hms sm.hms0 H
  have cv := fun e he => box_conv G h hh hN β mf κf ms κs u x y sm.sc sm.hκs sm.hms sm.hmsN (4 * 24 + 2) _ rfl rfl sm.h98
    h0 mo p X fam hL hP hZ e he
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨K, hK⟩ := cv e he
    exact ⟨K, fun k hk => hK (k + 1) (Nat.le_trans hk (Nat.le_add_right k 1))⟩
  · refine s_cauchy G h β h0 X _ cv (fun H hH => ?_)
    obtain ⟨P, hP'⟩ := hP H hH
    obtain ⟨c, τ, hc, hc0, hτ, hτ0, hcτ⟩ := hZ H
    have hβ := nn0 (sm.sc 0).hβ
    obtain ⟨N0, hN0⟩ := ZLowN.z_eventually G h hh hN H (hL H hH) P hP' β hβ mf ms (fun N => (sm.sc N).hmε) sm.hms sm.hmsN
      c τ hτ hτ0 hcτ
    refine LatSeqCauchy.lat_cauchy G h hh hN H β hβ (X H) (fam.ob H hH).bd c (nn0 hc) hc0 N0 (fun n hn => ?_)
    obtain ⟨j, ej⟩ := ZNGCauchy.le_dest hn
    rw [← ej]
    exact hN0 j

/-- **the connected correlation of two plaquettes in infinite volume** -/
def Cinf (β : Q) (h0 : Nat) (τ τ' : Nat → Nat) (c1 c2 c3 ν d1 d2 d3 : Nat) : RS := fun N =>
  ratR.add (Slim G h hh β h0 (X2 G τ τ' c1 c2 c3 ν d1 d2 d3) N)
    (ratR.neg (ratR.mul (Slim G h hh β h0 (X1 G τ c1 c2 c3 ν d1 d2 d3) N) (Slim G h hh β h0 (X1 G τ' c1 c2 c3 ν d1 d2 d3) N)))

include hh in
/-- **convergence of the connected correlation** -/
theorem conv_conn (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w h0 D : Nat) (h00 : 0 < h0) (hw : w ≤ h0) (hwD : w ≤ D + 1) (c1 c2 c3 ν d1 d2 d3 : Nat) (cd : Cd w c1 c2 c3 ν d1 d2 d3)
    (τ τ' : Nat → Nat) (tm : TM h0 D τ) (tm' : TM h0 D τ') :
    Conv (fun K => GapRnn.conn G h (K + 1) β (X1 G τ c1 c2 c3 ν d1 d2 d3 (K + 1)) (X1 G τ' c1 c2 c3 ν d1 d2 d3 (K + 1)))
      (Cinf G h hh β h0 τ τ' c1 c2 c3 ν d1 d2 d3) := by
  have f1 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 (D + 1) h00 _ _ (fam_one G h hh w h0 D hw hwD c1 c2 c3 ν d1 d2 d3 cd hN τ tm)
  have f2 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 (D + 1) h00 _ _ (fam_one G h hh w h0 D hw hwD c1 c2 c3 ν d1 d2 d3 cd hN τ' tm')
  have f3 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 (D + 1) h00 _ _
    (fam_two G h hh w h0 D hw hwD c1 c2 c3 ν d1 d2 d3 cd hN τ τ' tm tm')
  exact conv_sub _ _ _ _ f3.1 (conv_mul _ _ _ _ f1.2 f2.2 f1.1 f2.1)

include hh in
/-- **the mass-gap inequality in infinite volume, without error term** -/
theorem gap_inf (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w c1 c2 c3 ν d1 d2 d3 : Nat) (cd : Cd w c1 c2 c3 ν d1 d2 d3) (hν0 : ν ≠ 0) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) :
    RNonneg (rSub (rScale r (Cinf G h hh β (w + (a0 + 2) + st + 2) (fun _ => a0 + 2) (hi (a0 + 2)) c1 c2 c3 ν d1 d2 d3))
      (Cinf G h hh β (w + (a0 + 2) + st + 2) (fun _ => a0 + 2) (hi (a0 + 2 + st)) c1 c2 c3 ν d1 d2 d3)) := by
  obtain ⟨a, ea⟩ : ∃ a : Nat, a = a0 + 2 := ⟨_, rfl⟩
  rw [← ea]
  obtain ⟨h0, e0⟩ : ∃ h0 : Nat, h0 = w + a + st + 2 := ⟨_, rfl⟩
  rw [← e0]
  have h00 : 0 < h0 := by rw [e0]; exact Nat.succ_pos _
  have hw : w ≤ h0 := by rw [e0]; exact Nat.le.intro (show w + (a + st + 2) = w + a + st + 2 by lib_nat)
  have l1 : a + 1 < h0 := by rw [e0]; exact Nat.le.intro (show a + 1 + 1 + (w + st) = w + a + st + 2 by lib_nat)
  have l2 : a + st + 1 < h0 := by rw [e0]; exact Nat.le.intro (show a + st + 1 + 1 + w = w + a + st + 2 by lib_nat)
  have tm0 := tm_lo a h0 h0 l1 (Nat.le_trans (Nat.le_add_right a 1) (Nat.le_of_lt l1))
  have tm1 := tm_hi a h0 h0 l1 (Nat.le_of_lt l1)
  have tm2 := tm_hi (a + st) h0 h0 l2 (Nat.le_of_lt l2)
  have hwD : w ≤ h0 + 1 := Nat.le_trans hw (Nat.le_add_right _ _)
  have cA := conv_conn G h hh hN β mf κf ms κs u x y sm w h0 h0 h00 hw hwD c1 c2 c3 ν d1 d2 d3 cd _ _ tm0 tm1
  have cB := conv_conn G h hh hN β mf κf ms κs u x y sm w h0 h0 h00 hw hwD c1 c2 c3 ν d1 d2 d3 cd _ _ tm0 tm2
  refine gap_box _ _ _ _ r (nn0 hr) hr1 cA cB (fun e he => ?_)
  -- a slack e ≤ 1 is enough
  have small : ∃ e', qpos e' ∧ ratO.le e' e ∧ ratO.le e' ratR.one := by
    cases ratO.le_total e ratR.one with
    | inl g => exact ⟨e, he, ratO.le_refl e, g⟩
    | inr g => exact ⟨ratR.one, ⟨LibOF.nn_one ratR ratPos, HaarGenS.one_ne⟩, g, ratO.le_refl _⟩
  obtain ⟨e', he', hle, hle1⟩ := small
  obtain ⟨K0, hK0⟩ := BoxGap.box_gap G h hh hgrp hOX hN hB β (nn0 (sm.sc 0).hβ) c1 c2 c3 ν d1 d2 d3 w cd.h1 cd.h2 cd.h3
    cd.k1 cd.k2 cd.k3 cd.hν a0 st mf κf u x y ms κs (fun N => (sm.sc N).hmε) (fun N => (sm.sc N).hm1) (fun N => (sm.sc N).hκ1)
    (fun N => (sm.sc N).hκm) sm.hms sm.hms0 sm.hmsN sm.hκs (sm.sc 0).hu0 (sm.sc 0).hu1 (sm.sc 0).hx (sm.sc 0).hy
    (fun N => (sm.sc N).hsmall) (sm.sc 0).hxy r hr hr1 hur e' he' hle1
  refine ⟨K0 + h0, fun K hK => ?_⟩
  obtain ⟨b, s, eb, es, g⟩ := hK0 K (Nat.le_trans (Nat.le_add_right _ _) hK)
  rw [← ea] at eb g
  have hKh : h0 ≤ K := Nat.le_trans (Nat.le_add_left _ _) hK
  have cd' : Cd (2 * (K + 1)) c1 c2 c3 ν d1 d2 d3 :=
    cd_mono (Nat.le_trans (Nat.le_trans hw hKh) (Nat.le_trans (Nat.le_add_right K 1) (le_two (K + 1)))) cd
  have hKh1 : h0 ≤ K + 1 := Nat.le_trans hKh (Nat.le_add_right K 1)
  have m1 : a < K + 1 := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt l1) hKh1
  have m2 : a + st < K + 1 := Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt l2) hKh1
  have es' : a + st + s + 1 = 2 * K + 2 := by
    rw [← eb, ← es]
    lib_nat
  have pa := ob_lo G.N K c1 c2 c3 ν d1 d2 d3 cd' hN a m1
  have pb := ob_hi G.N K c1 c2 c3 ν d1 d2 d3 cd' hN hν0 a b m1 eb
  have ps := ob_hi G.N K c1 c2 c3 ν d1 d2 d3 cd' hN hν0 (a + st) s m2 es'
  intro t ht
  obtain ⟨N0, hN0⟩ := g t ht
  refine ⟨N0, fun N hNN => ?_⟩
  have q := hN0 N hNN
  have q' : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul r
      (GapRnn.conn G h (K + 1) β (FamObs.O G.N K (CSPlaq.wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) a) (FamObs.O G.N K (CSPlaq.wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) b) N)) e')
      (ratR.neg (GapRnn.conn G h (K + 1) β (FamObs.O G.N K (CSPlaq.wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) a) (FamObs.O G.N K (CSPlaq.wT G.N (K + 1) 0 c1 c2 c3 ν d1 d2 d3) s) N)))
      (ratR.neg t)) := q
  rw [conn_peq G h hh (K + 1) β _ _ _ _ pa pb N, conn_peq G h hh (K + 1) β _ _ _ _ pa ps N] at q'
  show ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul r
      (GapRnn.conn G h (K + 1) β (GapWilson.wq G.N (tq (K + 1) a c1 c2 c3 ν d1 d2 d3))
        (GapWilson.wq G.N (tq (K + 1) (hi a (K + 1)) c1 c2 c3 ν d1 d2 d3)) N)) e)
      (ratR.neg (GapRnn.conn G h (K + 1) β (GapWilson.wq G.N (tq (K + 1) a c1 c2 c3 ν d1 d2 d3))
        (GapWilson.wq G.N (tq (K + 1) (hi (a + st) (K + 1)) c1 c2 c3 ν d1 d2 d3)) N))) (ratR.neg t))
  have he2 : ratPos.nn (sub ratR e e') := hle
  refine nn_of_eq ?_ (ratPos.nn_add _ _ q' he2)
  generalize GapRnn.conn G h (K + 1) β (GapWilson.wq G.N (tq (K + 1) a c1 c2 c3 ν d1 d2 d3))
    (GapWilson.wq G.N (tq (K + 1) (hi a (K + 1)) c1 c2 c3 ν d1 d2 d3)) N = A
  generalize GapRnn.conn G h (K + 1) β (GapWilson.wq G.N (tq (K + 1) a c1 c2 c3 ν d1 d2 d3))
    (GapWilson.wq G.N (tq (K + 1) (hi (a + st) (K + 1)) c1 c2 c3 ν d1 d2 d3)) N = B
  unfold sub
  lib_ring

end

end GapInf

#print axioms GapInf.conv_sub
#print axioms GapInf.conv_mul
#print axioms GapInf.sPow_wT
#print axioms GapInf.ob_lo
#print axioms GapInf.ob_hi
#print axioms GapInf.conv_fam
#print axioms GapInf.conv_conn
#print axioms GapInf.gap_inf
