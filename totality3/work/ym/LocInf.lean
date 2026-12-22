/-
  ym/LocInf — T45C-g5 step g5-9d: the slack-free mass-gap inequality in infinite volume for an arbitrary local
  observable F₀ (a polynomial on finitely many links, |F₀| ≤ 1, the same observable in every periodic box), at strong
  coupling, for every gauge group with a Haar integral.  With O_a = S^a F₀ and O*_a = θ S^a F₀ (a = a₀ + 2) and the
  connected correlations C(X, Y) = ⟨XY⟩ − ⟨X⟩⟨Y⟩ in the limit along the periodic boxes (ym/BoxConv.Slim),
      r C(O_a, O*_a) ≥ C(O_a, O*_{a + st}),        u^st ≤ r²,
  as Cauchy sequences of rationals, with no error term.  This is ym/GapInf.gap_inf with the plaquette replaced by F₀.
    loc_gap      the gap inequality with slack e in all large boxes (ym/FamLim.fam_lim with the positions of ym/BoxGeo)
    Cpc, conv_pc the connected correlation of two pieces (ym/LocFam.Pc) and its convergence
    loc_lim      the gap inequality for any limits of the connected correlations along the boxes
    loc_inf      **the gap inequality in infinite volume**
  Lean 4 core only, no axioms.
-/
import ym.LocFam
import ym.GapInf
import ym.FamLim

namespace LocInf

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep WilsonMatch BoxLim BoxComp BoxConv LatQuad ThetaShiftP LinkShift LinkMask LocBox LocFam GapInf

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap inequality with slack e for a local observable, in every large box** -/
theorem loc_gap (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r))
    (e : Q) (he : qpos e) (he1 : ratO.le e ratR.one) :
    ∃ K0 : Nat, ∀ K, K0 ≤ K → ∃ b s, (a0 + 2) + b + 1 = 2 * K + 2 ∧ s + st = b ∧
      RNonneg (fun N => ratR.add (ratR.add (ratR.mul r
          (GapRnn.conn G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) (a0 + 2)) (FamObs.O G.N K (F0 (K + 1)) b) N)) e)
        (ratR.neg (GapRnn.conn G h (K + 1) β (FamObs.O G.N K (F0 (K + 1)) (a0 + 2)) (FamObs.O G.N K (F0 (K + 1)) s) N))) := by
  obtain ⟨k, hk⟩ := BoxLim.choose_k (ratR.mul r (FamLim.BcL (l0 :: Lk0).length κs y)) e he
  refine ⟨w + ((a0 + 2) + BoxGeo.sj st (k + 1) + m + 2), fun K hK => ?_⟩
  have hwK : w ≤ K + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right w _) hK) (Nat.le_add_right K 1)
  have hwK2 : w ≤ 2 * (K + 1) := Nat.le_trans hwK (le_two (K + 1))
  have hK' : (a0 + 2) + BoxGeo.sj st (k + 1) + m + 2 ≤ K := Nat.le_trans (Nat.le_add_left _ w) hK
  obtain ⟨q, eq⟩ := LibNatSub.le_ex hK'
  obtain ⟨K', b, a', Dd, tm, eK, eab, h0', htm, ham, ha', ham', et, elo, hD1, hD2, hj⟩ := BoxGeo.geo a0 st m k q
  have eKK : K' = K := eK.trans eq.symm
  rw [eKK] at eab ham ham' et elo hD2 hj
  obtain ⟨P, hP⟩ := BoxGap.plaq_pos K
  obtain ⟨c, τc, hc, hc0, hτ, hτ0, hcτ⟩ := zpos ms sm.hms sm.hms0 (K + 1)
  have hsp := (lb_mono hwK2 lc.lb).sp
  obtain ⟨E, hE, _, _, g⟩ := FamLim.fam_lim G h hh hgrp hOX hN hB K (BoxGap.links_pos K) P hP β (nn0 (sm.sc 0).hβ)
    (F0 (K + 1)) l0 Lk0 m lc.lb.tm hsp (lc.vars K hwK) (lc.bd K hwK)
    (a0 + 2) b eab tm st h0' k htm a' Dd ham ha' ham' et elo hD1 hD2 mf κf u x y ms κs (fun N => (sm.sc N).hmε)
    (fun N => (sm.sc N).hm1) (fun N => (sm.sc N).hκ1) (fun N => (sm.sc N).hκm) sm.hms sm.hms0 sm.hmsN sm.hκs
    (sm.sc 0).hu0 (sm.sc 0).hu1 (sm.sc 0).hx (sm.sc 0).hy (fun N => (sm.sc N).hsmall) (sm.sc 0).hxy c τc (nn0 hc) hc0 hτ hτ0
    hcτ r e hr hur (le0 he.1) he.2 he1 hk hj
  exact ⟨b, tm 0, eab, h0', RnnEps.drop_E _ _ r e E hE hr1 g⟩

/-- the connected correlation of two observables in infinite volume -/
def Cpc (β : Q) (h0 : Nat) (X Y : Nat → MP) : RS := fun N =>
  ratR.add (Slim G h hh β h0 (fun H => mpMul (X H) (Y H)) N)
    (ratR.neg (ratR.mul (Slim G h hh β h0 X N) (Slim G h hh β h0 Y N)))

include hh in
/-- **convergence of the connected correlation of two pieces** -/
theorem conv_pc (hN : 0 < G.N) (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (n n' h0 D : Nat) (h00 : 0 < h0) (S S' : Nat → List (Site × (Dir × Dir))) (X Y : Nat → MP)
    (pc : Pc G h hh n h0 D S X) (pc' : Pc G h hh n' h0 D S' Y) :
    Conv (fun K => GapRnn.conn G h (K + 1) β (X (K + 1)) (Y (K + 1))) (Cpc G h hh β h0 X Y) := by
  have f1 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n h0 D S X pc)
  have f2 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n' h0 D S' Y pc')
  have f3 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc2 G h hh n n' h0 D S S' X Y pc pc')
  exact conv_sub _ _ _ _ f3.1 (conv_mul _ _ _ _ f1.2 f2.2 f1.1 f2.1)

include hh in
/-- **the gap inequality for any limits of the connected correlations along the boxes** -/
theorem loc_lim (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r))
    (S T : RS)
    (cA : Conv (fun K => GapRnn.conn G h (K + 1) β (lo G F0 (a0 + 2) (K + 1)) (mir G F0 (a0 + 2) (K + 1))) S)
    (cB : Conv (fun K => GapRnn.conn G h (K + 1) β (lo G F0 (a0 + 2) (K + 1)) (mir G F0 (a0 + 2 + st) (K + 1))) T) :
    RNonneg (rSub (rScale r S) T) := by
  obtain ⟨a, ea⟩ : ∃ a : Nat, a = a0 + 2 := ⟨_, rfl⟩
  rw [← ea] at cA cB
  refine gap_box _ _ _ _ r (nn0 hr) hr1 cA cB (fun e he => ?_)
  have small : ∃ e', qpos e' ∧ ratO.le e' e ∧ ratO.le e' ratR.one := by
    cases ratO.le_total e ratR.one with
    | inl g => exact ⟨e, he, ratO.le_refl e, g⟩
    | inr g => exact ⟨ratR.one, ⟨LibOF.nn_one ratR ratPos, HaarGenS.one_ne⟩, g, ratO.le_refl _⟩
  obtain ⟨e', he', hle, hle1⟩ := small
  obtain ⟨K0, hK0⟩ := loc_gap G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc a0 st r hr hr1 hur e' he' hle1
  refine ⟨K0 + (a + st), fun K hK => ?_⟩
  obtain ⟨b, s, eb, es, g⟩ := hK0 K (Nat.le_trans (Nat.le_add_right _ _) hK)
  rw [← ea] at eb g
  have m2 : a + st < K + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hK)
  have m1 : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a st) m2
  have es' : a + st + s + 1 = 2 * K + 2 := by
    rw [← eb, ← es]
    lib_nat
  rw [FamObs.O_lo G.N K _ a m1, FamObs.O_hi G.N K _ a b m1 eb, FamObs.O_hi G.N K _ (a + st) s m2 es'] at g
  intro t ht
  obtain ⟨N0, hN0⟩ := g t ht
  refine ⟨N0, fun N hNN => ?_⟩
  have q' : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul r
      (GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 a (K + 1)) N)) e')
      (ratR.neg (GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 (a + st) (K + 1)) N)))
      (ratR.neg t)) := hN0 N hNN
  show ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul r
      (GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 a (K + 1)) N)) e)
      (ratR.neg (GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 (a + st) (K + 1)) N))) (ratR.neg t))
  have he2 : ratPos.nn (sub ratR e e') := hle
  refine nn_of_eq ?_ (ratPos.nn_add _ _ q' he2)
  generalize GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 a (K + 1)) N = A
  generalize GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 (a + st) (K + 1)) N = B
  unfold sub
  lib_ring

/-- the three pieces S^a F₀, θ S^a F₀, θ S^{a + st} F₀ in the boxes of half size at least h₀ = w + m + a + st + 2 -/
theorem pcs (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (w m : Nat) (hw0 : 0 < w) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a st : Nat)
    (ha0 : 0 < a) (h0 : Nat) (e0 : h0 = w + m + a + st + 2) :
    Pc G h hh (l0 :: Lk0).length h0 h0 (fun H => shSet H a (l0 :: Lk0)) (lo G F0 a) ∧
    Pc G h hh (l0 :: Lk0).length h0 h0 (fun H => mirSet H a (l0 :: Lk0)) (mir G F0 a) ∧
    Pc G h hh (l0 :: Lk0).length h0 h0 (fun H => mirSet H (a + st) (l0 :: Lk0)) (mir G F0 (a + st)) := by
  have hw : w ≤ h0 := by rw [e0]; exact Nat.le.intro (show w + (m + a + st + 2) = w + m + a + st + 2 by lib_nat)
  have l1 : m + a + 1 ≤ h0 := by rw [e0]; exact Nat.le.intro (show m + a + 1 + (w + st + 1) = w + m + a + st + 2 by lib_nat)
  have l2 : m + (a + st) + 1 ≤ h0 := by rw [e0]; exact Nat.le.intro (show m + (a + st) + 1 + (w + 1) = w + m + a + st + 2 by lib_nat)
  exact ⟨pc_lo G h hh w m h0 h0 a l0 Lk0 F0 hgrp hOX hN lc hw0 hw hw l1 (Nat.le_of_lt l1),
    pc_hi G h hh w m h0 h0 a l0 Lk0 F0 hgrp hOX hN lc hw0 hw hw ha0 l1 l1,
    pc_hi G h hh w m h0 h0 (a + st) l0 Lk0 F0 hgrp hOX hN lc hw0 hw hw (Nat.lt_of_lt_of_le ha0 (Nat.le_add_right a st)) l2 l2⟩

include hh in
/-- **the mass-gap inequality in infinite volume for a local observable, without error term** -/
theorem loc_inf (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (hw0 : 0 < w) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) :
    RNonneg (rSub (rScale r (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2))))
      (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2 + st)))) := by
  obtain ⟨p0, p1, p2⟩ := pcs G h hh hgrp hOX hN w m hw0 l0 Lk0 F0 lc (a0 + 2) st (Nat.succ_pos _) _ rfl
  exact loc_lim G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc a0 st r hr hr1 hur _ _
    (conv_pc G h hh hN β mf κf ms κs u x y sm _ _ _ _ (Nat.succ_pos _) _ _ _ _ p0 p1)
    (conv_pc G h hh hN β mf κf ms κs u x y sm _ _ _ _ (Nat.succ_pos _) _ _ _ _ p0 p2)

end

end LocInf

#print axioms LocInf.loc_gap
#print axioms LocInf.conv_pc
#print axioms LocInf.loc_lim
#print axioms LocInf.pcs
#print axioms LocInf.loc_inf
