/-
  ym/ObsCube — T45, CL3, local observables, step 7: after a closed box the means of all products of plaquettes converge.
    ot_ab      the trace with factors is at most the trace, at every order of truncation;  bo_all: the same in the box, in the limit
    MO         the means of every list of plaquettes, of any planes, with coordinates at most m, in two boxes differ by at most e
    so3        one doubling of the side 3;  moA, moB: the other sides, by exchange
    cyc_obs    all sides 2^(s+i+4), losses 1 + e, e ≤ 1/100, sites in the cube of side 2^s: the means before and after the doubling of all
               sides differ by at most 37.4 e
    obs_lim    **from a closed box: the means after j and after j + k doublings of all sides differ by at most 107 ep j, for all k**, for every
               product of plaquettes, of any number, with sites in the cube of side 2^s
    obs_ls     the same from the condition of ym/ClosedOne on one box: every s and every j ≥ s;  obs_small: small β, no further hypothesis
  So every polynomial in the plaquettes has an infinite-volume mean along the cubes, with the rate of ym/ExpLoss and with constants which
  depend neither on the volume nor on the number of plaquettes.  That some box closes is a hypothesis (OneCell), proved for small β only.
  The comparisons are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.ObsHalf
import ym.ObsSwap
import ym.MeanLim

namespace ObsCube

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox TrFlux LimLe GSeq BoxIter
open TwistBox (St pls sg)
open RadMom (ab ab_nn)
open YMChain (Pos)
open BoxDbl (b2 An Vm ta' ta_cl pr_pos cf_pos)
open ClosedStep (cm sq le_cg sd sd_big F0)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec Start)
open LossFall (Ls)
open ExpLoss (Lz o1 lnn ep ep_nn ep_le exp_loss ex_a ex_b)
open GBox (w01 w12 w23)
open WedgeConv (Mj)
open OpPow (Dom dom_cmp dom_tr)
open MultiIns (Pc pc_dom)
open MeanStep (Me Ge me_tr me_mono me_rf me_of pf_ge)
open MeanLim (me_cg lone ep_dn dn_mj bn mj_pow sd_inj)
open ObsBox (Ob Ok ot oq Wo wo_dom obs_cl)
open ObsSwap (Oz OkS OkM qo tO k_o ok_tO ok_s qo01 qo12 qo23 om01 om12 om23)

/-! ## the insertion is at most the partition function -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hσ in
theorem ot_ab (r m : Nat) (w : Ob) (hw : Ok L m w) (q : Nat) : ab ratR ratO (ot L g σ r m w q) (ta' L g σ (r + 1 + m) q) := by
  have W : ∀ j, j ≤ m → Dom (Sl L) (Wo L g σ q w j) (Vm L g σ q) := fun j _ => wo_dom L g σ hσ q m w hw j
  have hV : Dom (Sl L) (Vm L g σ q) (Vm L g σ q) := fun x y hx hy ux uy => TrunProd.ab_self _ (ab_nn ratR ratO _ _ (W 0 (Nat.zero_le _) x y hx hy ux uy))
  have hk : ∀ n, Dom (Sl L) (kp (Sl L) (Vm L g σ q) n) (kp (Sl L) (Vm L g σ q) n) := fun n => by
    induction n with
    | zero => exact hV
    | succ n ih => exact dom_cmp _ _ _ _ _ hV ih
  have d := dom_tr (Sl L) _ _ (dom_cmp (Sl L) _ _ _ _ (pc_dom (Sl L) (Vm L g σ q) m (Wo L g σ q w) W) (hk r))
  have e : tr (Sl L) (cmp (Sl L) (kp (Sl L) (Vm L g σ q) m) (kp (Sl L) (Vm L g σ q) r)) = tr (Sl L) (kp (Sl L) (Vm L g σ q) (r + 1 + m)) := by
    rw [show r + 1 + m = m + r + 1 by lib_nat]
    exact (tr_ext (Sl L) _ _ (kp_add (Sl L) (Vm L g σ q) r m)).symm
  rw [e] at d
  exact RadMom.ab_mul ratR ratO _ _ _ (pr_pos _ (cf_pos (od q)) _).1 d

end

/-- all sides are larger than m -/
def Sm (m : Nat) (s : St) : Prop := m < s.1 ∧ m < s.2.1 ∧ m < s.2.2.1 ∧ m < s.2.2.2

theorem sm_ok (m : Nat) (s : St) (h : Sm m s) (w : Oz) (hw : OkM m w) : OkS s w := ok_s m s h.1 h.2.1 h.2.2.1 h.2.2.2 w hw

theorem dd_le (m a : Nat) (h : m ≤ a) : m ≤ dd a := Nat.le_trans h (Nat.le_trans (Nat.le_add_right a a) (Nat.le_succ _))

theorem ms (m a : Nat) (h : m ≤ a) : m < sd a := Nat.lt_succ_of_le (dd_le m _ (dd_le m a h))

theorem sm_sd (m a b d t : Nat) (ha : m ≤ a) (hb : m ≤ b) (hd : m ≤ d) (ht : m ≤ t) : Sm m (sd a, sd b, sd d, sd t) := ⟨ms m a ha, ms m b hb, ms m d hd, ms m t ht⟩

theorem mj_le (s : Nat) : ∀ k, Mj s ≤ Mj (s + k)
  | 0 => Nat.le_refl _
  | k + 1 => dd_le _ _ (mj_le s k)

/-- the means of all products of plaquettes with coordinates at most m, in two boxes -/
def MO (g : Q) (m : Nat) (s s' : St) (e : Q) : Prop :=
  ∀ w : Oz, OkM m w → Me (qo s (sg F0) (b2 g) w) (PF s F0 (b2 g)) (qo s' (sg F0) (b2 g) w) (PF s' F0 (b2 g)) e

section
variable (g : Q) (hg : ratO.le ratR.zero g)

section
include hg

theorem bo_all (m a b d t : Nat) (ha : m ≤ a) (hb : m ≤ b) (hd : m ≤ d) (ht : m ≤ t) (w : Oz) (hw : OkM m w) :
    Le (qo (sd a, sd b, sd d, sd t) (sg F0) (b2 g) w) (PF (sd a, sd b, sd d, sd t) F0 (b2 g)) ∧
    Le (fun q => ratR.neg (qo (sd a, sd b, sd d, sd t) (sg F0) (b2 g) w q)) (PF (sd a, sd b, sd d, sd t) F0 (b2 g)) := by
  have os := sm_ok m _ (sm_sd m a b d t ha hb hd ht) w hw
  have ow := ok_tO (sd a, sd b, sd d) m (ms m a ha) (ms m b hb) (ms m d hd) w hw
  have pn : ∀ q, An (sd a, sd b, sd d) g s0 (dd (dd t)) q = PF (sd a, sd b, sd d, sd t) F0 (b2 g) q := fun q => pn_0 q (sd a, sd b, sd d) _ g
  have kq : ∀ q, oq (sd a, sd b, sd d) g s0 (dd (dd t)) (tO w) q = qo (sd a, sd b, sd d, sd t) (sg F0) (b2 g) w q := k_o g (sd a, sd b, sd d) (dd (dd t)) w os
  have hn : m + 1 ≤ dd (dd t) := Nat.succ_le_succ (Nat.le_trans (dd_le m t ht) (Nat.le_add_right _ _))
  obtain ⟨r, hr⟩ := LibNatSub.le_ex hn
  have hr' : r + 1 + m = dd (dd t) := by
    rw [hr]
    lib_nat
  have c := obs_cl (sd a, sd b, sd d) g s0 hg s0_ab r m (tO w) ow
  have ac := ta_cl (sd a, sd b, sd d) g s0 hg s0_ab (r + 1 + m)
  have bb := ot_ab (sd a, sd b, sd d) g s0 s0_ab r m (tO w) ow
  rw [hr'] at c ac
  rw [hr'] at bb
  constructor
  · exact le_cg _ _ _ _ kq pn (le_tr _ _ _ _ (fun q => (bb q).1) c ac)
  · refine le_cg _ _ _ _ (fun q => congrArg ratR.neg (kq q)) pn (le_tr _ _ _ _ (fun q => ?_) (InPlane.neg_cl _ _ c) ac)
    exact (bb q).2

theorem qo_bd (m a b d t : Nat) (ha : m ≤ a) (hb : m ≤ b) (hd : m ≤ d) (ht : m ≤ t) (w : Oz) (hw : OkM m w) : Bd (qo (sd a, sd b, sd d, sd t) (sg F0) (b2 g) w) := by
  have os := sm_ok m _ (sm_sd m a b d t ha hb hd ht) w hw
  have ow := ok_tO (sd a, sd b, sd d) m (ms m a ha) (ms m b hb) (ms m d hd) w hw
  obtain ⟨B, B0, hB⟩ := ObsMean.oq_bd (sd a, sd b, sd d) g s0 hg s0_ab (dd (dd t)) m (dd_le m _ (dd_le m t ht)) (tO w) ow
  exact ⟨B, B0, fun q => by
    have h := hB q
    rw [k_o g (sd a, sd b, sd d) (dd (dd t)) w os q] at h
    exact h⟩

/-- **one doubling of the side 3** -/
theorem so3 (s i t : Nat) (ht : t = Mj (s + (i + 2))) (a b d : Nat) (x0 x1 x2 e : Q) (h : Lz g (a, b, d, t) x0 x1 x2 e) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e (l 5000))
    (ha : Mj s ≤ a := by assumption) (hb : Mj s ≤ b := by assumption) (hd : Mj s ≤ d := by assumption) :
    MO g (Mj s) (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) (ratR.add e e) := fun w hw => by
  have hm : Mj s ≤ t := by
    rw [ht]
    exact mj_le s (i + 2)
  have e1 : ratO.le e ratR.one := ratO.le_trans _ _ _ h1 (le_dec (.l 5000) .o (by decide +kernel))
  have hL : 1 < sd a ∧ 1 < sd b ∧ 1 < sd d := ⟨sd_big a, sd_big b, sd_big d⟩
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have lz : Le (sq (An (sd a, sd b, sd d) g s0 (dd t))) (cm (ratR.add ratR.one e) (An (sd a, sd b, sd d) g s0 (dd (dd t)))) :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => congrArg (ratR.mul (o1 e)) (pn (dd (dd t)) m).symm) h.l3
  have hA := TimeDecay.dbl (sd a, sd b, sd d) g s0 hg s0_ab t e e1 h0 (SixPlane.an_nn (sd a, sd b, sd d) g s0 hg s0_ab hL (dd t + dd t)) lz
  have ee : ratO.le (ratR.mul e e) e := ratO.le_trans _ _ _ (GramCorr.mr _ _ _ e1 h0) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul e))
  have gA := pf_ge g hg a b d t
  have gB := pf_ge g hg a b d (dd t)
  have hB : Le (sq (PF (sd a, sd b, sd d, sd t) F0 (b2 g))) (cm (ratR.add ratR.one e) (PF (sd a, sd b, sd d, sd (dd t)) F0 (b2 g))) :=
    le_tran _ _ _ (le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn _ m)) (fun m => congrArg (ratR.mul (ratR.add ratR.one (ratR.mul e e))) (pn _ m)) hA)
      (le_of _ _ (fun m => GramCorr.mr _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) ee) (ratO.le_trans _ _ _ one_nn (gB.ge m))))
  have hdt := dd_le (Mj s) t hm
  have k1 := k_o g (sd a, sd b, sd d) (dd (dd t)) w (sm_ok (Mj s) _ (sm_sd (Mj s) a b d t ha hb hd hm) w hw)
  have k2 := k_o g (sd a, sd b, sd d) (dd (dd (dd t))) w (sm_ok (Mj s) _ (sm_sd (Mj s) a b d (dd t) ha hb hd hdt) w hw)
  have dq := ObsHalf.ob_side g hg a b d s i t ht x0 x1 x2 e h h0 h1 (tO w) (ok_tO (sd a, sd b, sd d) (Mj s) (ms _ a ha) (ms _ b hb) (ms _ d hd) w hw)
  have d1 : Le (fun q => ratR.mul (qo (sd a, sd b, sd d, sd t) (sg F0) (b2 g) w q) (PF (sd a, sd b, sd d, sd t) F0 (b2 g) q))
      (fun q => ratR.add (qo (sd a, sd b, sd d, sd (dd t)) (sg F0) (b2 g) w q) (ratR.mul e (sq (PF (sd a, sd b, sd d, sd t) F0 (b2 g)) q))) :=
    le_cg _ _ _ _ (fun q => congr (congrArg ratR.mul (k1 q)) (pn _ q)) (fun q => congr (congrArg ratR.add (k2 q)) (congrArg (fun x => ratR.mul e (ratR.mul x x)) (pn _ q))) dq.1
  have d2 : Le (qo (sd a, sd b, sd d, sd (dd t)) (sg F0) (b2 g) w)
      (fun q => ratR.add (ratR.mul (qo (sd a, sd b, sd d, sd t) (sg F0) (b2 g) w q) (PF (sd a, sd b, sd d, sd t) F0 (b2 g) q)) (ratR.mul e (sq (PF (sd a, sd b, sd d, sd t) F0 (b2 g)) q))) :=
    le_cg _ _ _ _ k2 (fun q => congr (congrArg ratR.add (congr (congrArg ratR.mul (k1 q)) (pn _ q))) (congrArg (fun x => ratR.mul e (ratR.mul x x)) (pn _ q))) dq.2
  have bq := bo_all g hg (Mj s) a b d (dd t) ha hb hd hdt w hw
  exact me_of _ _ _ _ e h0 (qo_bd g hg (Mj s) a b d t ha hb hd hm w hw) (qo_bd g hg (Mj s) a b d (dd t) ha hb hd hdt w hw) gA gB d1 d2 bq.1 bq.2 (ClosedStep.dbl0 g hg (sd a, sd b, sd d) (dd t)) hB

end

/-! ## exchanges of the sides -/

theorem mo01 (e : Q) (m : Nat) (s s' : St) (hs : Sm m s) (hs' : Sm m s') (h : MO g m (w01 s) (w01 s') e) : MO g m s s' e := fun w hw =>
  me_cg (qo01 s (sg F0) (b2 g) w (sm_ok m s hs w hw)) (zn01 s (sg F0) (b2 g)) (qo01 s' (sg F0) (b2 g) w (sm_ok m s' hs' w hw)) (zn01 s' (sg F0) (b2 g)) (h _ (om01 m w hw))

theorem mo12 (e : Q) (m : Nat) (s s' : St) (hs : Sm m s) (hs' : Sm m s') (h : MO g m (w12 s) (w12 s') e) : MO g m s s' e := fun w hw =>
  me_cg (qo12 s (sg F0) (b2 g) w (sm_ok m s hs w hw)) (zn12 s (sg F0) (b2 g)) (qo12 s' (sg F0) (b2 g) w (sm_ok m s' hs' w hw)) (zn12 s' (sg F0) (b2 g)) (h _ (om12 m w hw))

theorem mo23 (e : Q) (m : Nat) (s s' : St) (hs : Sm m s) (hs' : Sm m s') (h : MO g m (w23 s) (w23 s') e) : MO g m s s' e := fun w hw =>
  me_cg (qo23 s (sg F0) (b2 g) w (sm_ok m s hs w hw)) (zn23 s (sg F0) (b2 g)) (qo23 s' (sg F0) (b2 g) w (sm_ok m s' hs' w hw)) (zn23 s' (sg F0) (b2 g)) (h _ (om23 m w hw))

theorem moA (e : Q) (m a b d t a' b' d' t' : Nat) (h : MO g m (sd b, sd a, sd t, sd d) (sd b', sd a', sd t', sd d') e)
    (ha : m ≤ a := by assumption) (hb : m ≤ b := by assumption) (hd : m ≤ d := by assumption) (ht : m ≤ t := by assumption)
    (ha' : m ≤ a' := by assumption) (hb' : m ≤ b' := by assumption) (hd' : m ≤ d' := by assumption) (ht' : m ≤ t' := by assumption) :
    MO g m (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e :=
  mo01 g e m _ _ (sm_sd m a b d t ha hb hd ht) (sm_sd m a' b' d' t' ha' hb' hd' ht') (mo23 g e m _ _ (sm_sd m b a d t hb ha hd ht) (sm_sd m b' a' d' t' hb' ha' hd' ht') h)

theorem moB (e : Q) (m a b d t a' b' d' t' : Nat) (h : MO g m (sd d, sd t, sd a, sd b) (sd d', sd t', sd a', sd b') e)
    (ha : m ≤ a := by assumption) (hb : m ≤ b := by assumption) (hd : m ≤ d := by assumption) (ht : m ≤ t := by assumption)
    (ha' : m ≤ a' := by assumption) (hb' : m ≤ b' := by assumption) (hd' : m ≤ d' := by assumption) (ht' : m ≤ t' := by assumption) :
    MO g m (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e :=
  mo12 g e m _ _ (sm_sd m a b d t ha hb hd ht) (sm_sd m a' b' d' t' ha' hb' hd' ht') (mo01 g e m _ _ (sm_sd m a d b t ha hd hb ht) (sm_sd m a' d' b' t' ha' hd' hb' ht')
    (mo23 g e m _ _ (sm_sd m d a b t hd ha hb ht) (sm_sd m d' a' b' t' hd' ha' hb' ht') (mo12 g e m _ _ (sm_sd m d a t b hd ha ht hb) (sm_sd m d' a' t' b' hd' ha' ht' hb') h)))

include hg

theorem mo_tr (m a b d t a' b' d' t' a2 b2' d2 t2 : Nat) (e f : Q) (h : MO g m (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e)
    (k : MO g m (sd a', sd b', sd d', sd t') (sd a2, sd b2', sd d2, sd t2) f)
    (ha : m ≤ a := by assumption) (hb : m ≤ b := by assumption) (hd : m ≤ d := by assumption) (ht : m ≤ t := by assumption)
    (ha' : m ≤ a' := by assumption) (hb' : m ≤ b' := by assumption) (hd' : m ≤ d' := by assumption) (ht' : m ≤ t' := by assumption)
    (h1 : m ≤ a2 := by assumption) (h2 : m ≤ b2' := by assumption) (h3 : m ≤ d2 := by assumption) (h4 : m ≤ t2 := by assumption) :
    MO g m (sd a, sd b, sd d, sd t) (sd a2, sd b2', sd d2, sd t2) (ratR.add e f) := fun w hw =>
  me_tr _ _ _ _ _ _ e f (qo_bd g hg m a b d t ha hb hd ht w hw) (qo_bd g hg m a' b' d' t' ha' hb' hd' ht' w hw) (qo_bd g hg m a2 b2' d2 t2 h1 h2 h3 h4 w hw)
    (pf_ge g hg a b d t) (pf_ge g hg a' b' d' t') (pf_ge g hg a2 b2' d2 t2) (h w hw) (k w hw)

theorem mo_mono (m a b d t a' b' d' t' : Nat) (e f : Q) (hef : ratO.le e f) (h : MO g m (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') e) :
    MO g m (sd a, sd b, sd d, sd t) (sd a', sd b', sd d', sd t') f := fun w hw => me_mono _ _ _ _ e f (pf_ge g hg a b d t) (pf_ge g hg a' b' d' t') hef (h w hw)

/-! ## all four sides -/

/-- **the change of the means when all sides are doubled** -/
theorem cyc_obs (s i r : Nat) (hr : r = Mj (s + (i + 2))) (e : Q) (he : ratO.le ratR.zero e) (h1 : ratO.le e (l 100)) (h : Lz g (r, r, r, r) e e e e) :
    MO g (Mj s) (sd r, sd r, sd r, sd r) (sd (dd r), sd (dd r), sd (dd r), sd (dd r)) (ratR.mul (l 374000) e) := by
  have hm : Mj s ≤ r := by rw [hr]; exact mj_le s (i + 2)
  have hd : Mj s ≤ dd r := Nat.le_trans hm (Nat.le_trans (Nat.le_add_right r r) (Nat.le_succ _))
  have P : ∀ s, ratO.le ratR.zero s → ratO.le ratR.zero (ratR.mul (l 22000) s) := fun s hs => ratO.mul_nonneg _ _ (lnn _) hs
  have U : ∀ s n k, ClosedCyc.le (.mul (.l 22000) (.l n)) (.l k) = true → ratO.le s (l n) → ratO.le (ratR.mul (l 22000) s) (l k) := fun s n k c hs =>
    ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (lnn _) hs) (le_dec (.mul (.l 22000) (.l n)) (.l k) c)
  have p1 := P e he
  have p2 := P _ p1
  have p3 := P _ p2
  have u1 := U e 100 220 (by decide +kernel) h1
  have u2 := U _ 220 484 (by decide +kernel) u1
  have u3 := U _ 484 1065 (by decide +kernel) u2
  have L : ∀ n k, ClosedCyc.le (.l n) (.l k) = true → ratO.le (l n) (l k) := fun n k c => le_dec (.l n) (.l k) c
  have a1 := lone g hg r r r r e he (ratO.le_trans _ _ _ h1 (L _ _ (by decide +kernel))) h
  have m1 := so3 g hg s i r hr r r r _ _ _ e h he (ratO.le_trans _ _ _ h1 (L _ _ (by decide +kernel)))
  have a1' : Lz g (r, r, dd r, r) _ _ _ _ := ex_a g _ _ _ _ _ a1
  have a2 := lone g hg r r (dd r) r _ p1 (ratO.le_trans _ _ _ u1 (L _ _ (by decide +kernel))) a1'
  have m2 := moA g _ (Mj s) r r r (dd r) r r (dd r) (dd r) (so3 g hg s i r hr r r (dd r) _ _ _ _ a1' p1 (ratO.le_trans _ _ _ u1 (L _ _ (by decide +kernel))))
  have a2' : Lz g (dd r, dd r, r, r) _ _ _ _ := ex_b g _ _ _ _ _ a2
  have a3 := lone g hg (dd r) (dd r) r r _ p2 (ratO.le_trans _ _ _ u2 (L _ _ (by decide +kernel))) a2'
  have m3 := moB g _ (Mj s) r r (dd r) (dd r) r (dd r) (dd r) (dd r) (so3 g hg s i r hr (dd r) (dd r) r _ _ _ _ a2' p2 (ratO.le_trans _ _ _ u2 (L _ _ (by decide +kernel))))
  have a3' : Lz g (dd r, dd r, dd r, r) _ _ _ _ := ex_a g _ _ _ _ _ a3
  have m4 := moB g _ (Mj s) r (dd r) (dd r) (dd r) (dd r) (dd r) (dd r) (dd r) (moA g _ (Mj s) (dd r) (dd r) r (dd r) (dd r) (dd r) (dd r) (dd r)
    (so3 g hg s i r hr (dd r) (dd r) (dd r) _ _ _ _ a3' p3 (ratO.le_trans _ _ _ u3 (L _ _ (by decide +kernel)))))
  have t := mo_tr g hg (Mj s) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mo_tr g hg (Mj s) _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 m2) (mo_tr g hg (Mj s) _ _ _ _ _ _ _ _ _ _ _ _ _ _ m3 m4)
  refine mo_mono g hg (Mj s) _ _ _ _ _ _ _ _ _ _ ?_ t
  have c := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.add (.add .o .o) (.add (.l 22000) (.l 22000))) (.add (.add (.mul (.l 22000) (.l 22000)) (.mul (.l 22000) (.l 22000)))
    (.add (.mul (.l 22000) (.mul (.l 22000) (.l 22000))) (.mul (.l 22000) (.mul (.l 22000) (.l 22000)))))) (.l 374000) (by decide +kernel))) he
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
  change ratR.mul (ratR.add (l 374000) (ratR.neg (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add (l 22000) (l 22000))) (ratR.add (ratR.add (ratR.mul (l 22000) (l 22000)) (ratR.mul (l 22000) (l 22000)))
    (ratR.add (ratR.mul (l 22000) (ratR.mul (l 22000) (l 22000))) (ratR.mul (l 22000) (ratR.mul (l 22000) (l 22000)))))))) e = _
  generalize l 374000 = v
  generalize l 22000 = u
  lib_ring

/-! ## the limit -/

/-- **the means converge** -/
theorem obs_lim (s n r : Nat) (hr : r = Mj n) (h : Start g (r, r, r, r)) : ∀ k j i, n + j = s + (i + 2) → MO g (Mj s) (bn r j) (bn r (j + k)) (ratR.mul (l 1070000) (ep j))
  | 0, j, _, _ => mo_mono g hg (Mj s) _ _ _ _ _ _ _ _ ratR.zero _ (ratO.mul_nonneg _ _ (lnn _) (ep_nn j)) (fun _ _ => me_rf _ _)
  | k + 1, j, i, hj => by
    have rj : ClosedCyc.dn r j = Mj (s + (i + 2)) := by rw [hr, dn_mj, hj]
    have c := cyc_obs g hg s i (ClosedCyc.dn r j) rj (ep j) (ep_nn j) (ep_le j) (exp_loss g hg r h j)
    have d := obs_lim s n r hr h k (j + 1) (i + 1) (by rw [← Nat.add_assoc, hj]; lib_nat)
    rw [show j + 1 + k = j + (k + 1) by lib_nat] at d
    have hm : Mj s ≤ ClosedCyc.dn r j := by rw [rj]; exact mj_le s (i + 2)
    have hd : Mj s ≤ dd (ClosedCyc.dn r j) := dd_le _ _ hm
    have hm1 : Mj s ≤ ClosedCyc.dn r (j + 1) := hd
    have hm2 : Mj s ≤ ClosedCyc.dn r (j + (k + 1)) := by
      rw [hr, dn_mj, show n + (j + (k + 1)) = s + (i + 2 + (k + 1)) by rw [← Nat.add_assoc n j, hj]; lib_nat]
      exact mj_le s _
    refine mo_mono g hg (Mj s) _ _ _ _ _ _ _ _ _ _ ?_ (mo_tr g hg (Mj s) _ _ _ _ _ _ _ _ _ _ _ _ _ _ c d)
    have a := LimLe.le_mulr _ _ _ (lnn 1070000) (ep_dn j)
    have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec (.add (.l 374000) (.mul (.l 1070000) (.l 6483))) (.l 1070000) (by decide +kernel))) (ep_nn j)
    refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) a) ?_
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
    change ratR.mul (ratR.add (l 1070000) (ratR.neg (ratR.add (l 374000) (ratR.mul (l 1070000) (l 6483))))) (ep j) = _
    generalize l 1070000 = u
    generalize l 6483 = v
    generalize l 374000 = w
    generalize ep j = x
    lib_ring

end

/-! ## from the condition on one box -/

/-- **one box with the condition of ym/ClosedOne: all local products of plaquettes** -/
theorem obs_ls (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (h : Ls g k (l 10170)) :
    ∃ r, (∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j)) ∧ ∀ s e n, MO g (Mj s) (bn r (s + e)) (bn r (s + e + n)) (ratR.mul (l 1070000) (ep (s + e))) := by
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k h
  have q := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, fun j => ClosedCyc.sd_pow _ _ e5 j, fun s e n => obs_lim g hg s (k + 3 + 2) _ (sd_inj _ _ (e5.trans (mj_pow (k + 3 + 2)).symm)) q n (s + e) (k + 3 + e) (by lib_nat)⟩

/-- **small β** -/
theorem obs_small : ∃ G0, Pos ratR ratO G0 ∧ ∃ k, ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 →
    ∃ r, (∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j)) ∧ ∀ s e n, MO g (Mj s) (bn r (s + e)) (bn r (s + e + n)) (ratR.mul (l 1070000) (ep (s + e))) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  exact ⟨G0, p0, k, fun g hg hl => obs_ls g hg k (h g hg hl)⟩

end ObsCube

#print axioms ObsCube.ot_ab
#print axioms ObsCube.bo_all
#print axioms ObsCube.so3
#print axioms ObsCube.moB
#print axioms ObsCube.cyc_obs
#print axioms ObsCube.obs_lim
#print axioms ObsCube.obs_ls
#print axioms ObsCube.obs_small
