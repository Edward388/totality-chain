/-
  ym/ObsClu — T45, CL3, connected correlations, step 12e: exponential clustering of all products of plaquettes in large boxes of any shape.
    spread     the time side is kept and the other three sides are doubled k times: a loss 1 + e becomes at most 1 + 8.445^k e
    cube_corr  the connected correlation in a cube 32 times as large as the scale R of the separation
    clust      **after a closed box, with R = 2^(n+j+5) − 1 after j + 5 doublings: for two products w1, w2 of plaquettes in the cube of side
               2^c and a time shift T with 2^c + 2 R + 2 ≤ T ≤ 8 R + 8 − 2^c, in every box whose sides are 32 (R + 1) · 4 times powers of two,
               |⟨w1 · (w2 shifted by T)⟩ − ⟨w1⟩⟨w2⟩| ≤ 94000 ep (j + 5) + δ at all large orders of truncation, for every δ > 0**
    clust_small  for small β there is no further hypothesis
  64.83 ep j = 0.6483^(2^j), and 2^j is proportional to R, so the bound is exponentially small in the separation T.  It does not depend on the
  box, so it holds for the infinite volume values of ym/ObsVal.  The ranges of T for successive j overlap once 2^c is small against R.  The
  constants depend neither on the volume nor on the number of plaquettes.  That some box closes is a hypothesis in clust (OneCell, open).
  Lean 4 core only, no axioms.
-/
import ym.CorrDec
import ym.ObsShift

namespace ObsClu

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq BoxIter
open TwistBox (St sg)
open RadMom (ab ab_add)
open YMChain (Pos)
open BoxDbl (b2 b2_nn An an_bd)
open ClosedStep (cm sq le_cg sd hd sd_big F0)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec Start)
open ExpLoss (Lz o1 lnn ep ep_nn ep_le exp_loss ex_b lweak)
open PairBox (t1 t2)
open WedgeConv (Mj)
open MeanStep (Ge pf_ge)
open MeanLim (dn_mj)
open InfMean (qq me_q ge_pos inv_ab)
open ObsSwap (Oz OkS OkM oks_tl qo tO ok_tO k_o)
open ObsShift (ts tk tk_ok)
open ObsVal (mo ep_an)
open ObsCube (sm_ok sm_sd mj_le bo_all)
open ObsShape (obs_cube)
open CorrBox (Dc corr_box)
open CorrDec (quart num)

/-! ## the loss when the time side is kept -/

/-- 8.445^k e -/
def qx : Nat → Q → Q
  | 0, e => e
  | k + 1, e => ratR.mul (l 84450) (qx k e)

theorem qx_nn (e : Q) (he : ratO.le ratR.zero e) : ∀ k, ratO.le ratR.zero (qx k e)
  | 0 => he
  | k + 1 => ratO.mul_nonneg _ _ (lnn _) (qx_nn e he k)

theorem qx_mono (e e' : Q) (h : ratO.le e e') : ∀ k, ratO.le (qx k e) (qx k e')
  | 0 => h
  | k + 1 => LimLe.le_mulr _ _ _ (lnn _) (qx_mono e e' h k)

theorem sq_lin (N : Nat) (x : Q) (hx : ratO.le ratR.zero x) (h1 : ratO.le x (l 100)) (hN : ClosedCyc.le (.mul (.l N) (.l 100)) (.l 84450) = true) :
    ratO.le (ratR.mul (l N) (ratR.mul x x)) (ratR.mul (l 84450) x) := by
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (lnn N) hx) (UVRec.to_sub ratR ratO _ _ h1)
  have b := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (le_dec _ _ hN)) hx
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.mul (ratR.mul (l N) x) (ratR.add (l 100) (ratR.neg x))) (ratR.mul (ratR.add (l 84450) (ratR.neg (ratR.mul (l N) (l 100)))) x) = _
  generalize l N = u
  generalize l 100 = v
  generalize l 84450 = w
  lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- **three sides doubled k times** -/
theorem spread (t : Nat) (e : Q) (he : ratO.le ratR.zero e) (h : Lz g (t, t, t, t) e e e e) : ∀ k, (∀ i, i < k → ratO.le (qx i e) (l 100)) →
    Lz g (ClosedCyc.dn t k, ClosedCyc.dn t k, ClosedCyc.dn t k, t) (qx k e) (qx k e) (qx k e) (qx k e)
  | 0, _ => h
  | k + 1, H => by
    have ih := spread t e he h k (fun i hi => H i (Nat.lt_succ_of_lt hi))
    have x0 := qx_nn e he k
    have x1 := H k (Nat.lt_succ_self k)
    have q := quart g hg (ClosedCyc.dn t k) t (ClosedCyc.dn t k) (ClosedCyc.dn t k) (qx k e) x0 x1 (ex_b g _ _ _ _ _ ih)
    exact lweak g hg _ _ _ _ _ _ q (sq_lin 124510 _ x0 x1 (by decide +kernel)) (sq_lin 144550 _ x0 x1 (by decide +kernel)) (sq_lin 83840 _ x0 x1 (by decide +kernel)) (ratO.le_refl _)

end

/-- ep 5 as an expression -/
def E5 : ClosedCyc.Ex :=
  let s : ClosedCyc.Ex → ClosedCyc.Ex := fun x => .mul (.l 648300) (.mul x x)
  s (s (s (s (s (.l 100)))))

theorem ep5 (j : Nat) : ratO.le (ep (j + 5)) (ep 5) := by
  rw [Nat.add_comm j 5]
  exact ep_an 5 j

theorem small (j : Nat) : ∀ i, i < 5 → ratO.le (qx i (ep (j + 5))) (l 100)
  | 0, _ => ratO.le_trans _ _ _ (qx_mono _ _ (ep5 j) 0) (le_dec E5 (.l 100) (by decide +kernel))
  | 1, _ => ratO.le_trans _ _ _ (qx_mono _ _ (ep5 j) 1) (le_dec (.mul (.l 84450) E5) (.l 100) (by decide +kernel))
  | 2, _ => ratO.le_trans _ _ _ (qx_mono _ _ (ep5 j) 2) (le_dec (.mul (.l 84450) (.mul (.l 84450) E5)) (.l 100) (by decide +kernel))
  | 3, _ => ratO.le_trans _ _ _ (qx_mono _ _ (ep5 j) 3) (le_dec (.mul (.l 84450) (.mul (.l 84450) (.mul (.l 84450) E5))) (.l 100) (by decide +kernel))
  | 4, _ => ratO.le_trans _ _ _ (qx_mono _ _ (ep5 j) 4) (le_dec (.mul (.l 84450) (.mul (.l 84450) (.mul (.l 84450) (.mul (.l 84450) E5)))) (.l 100) (by decide +kernel))
  | i + 5, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))) (Nat.not_lt_zero i)

/-! ## the lists -/

theorem sh_0 : ∀ v : ObsBox.Ob, ObsRP.sh 0 v = v
  | [] => rfl
  | e :: v => by
    show (e.1, 0 + e.2.1, e.2.2) :: ObsRP.sh 0 v = e :: v
    rw [sh_0 v, Nat.zero_add]

theorem sh_1 (T : Nat) : ∀ v : ObsBox.Ob, ObsRP.sh 1 (ObsRP.sh T v) = ObsRP.sh (T + 1) v
  | [] => rfl
  | e :: v => by
    show (e.1, 1 + (T + e.2.1), e.2.2) :: ObsRP.sh 1 (ObsRP.sh T v) = (e.1, T + 1 + e.2.1, e.2.2) :: ObsRP.sh (T + 1) v
    rw [sh_1 T v, show 1 + (T + e.2.1) = T + 1 + e.2.1 by lib_nat]

theorem to_ts : ∀ w : Oz, tO (ts 3 w) = ObsRP.sh 1 (tO w)
  | [] => rfl
  | e :: w => by
    show ((e.1.1, e.1.2.1, e.1.2.2.1), e.1.2.2.2 + 1, e.2) :: tO (ts 3 w) = ((e.1.1, e.1.2.1, e.1.2.2.1), 1 + e.1.2.2.2, e.2) :: ObsRP.sh 1 (tO w)
    rw [to_ts w, Nat.add_comm 1 e.1.2.2.2]

/-- the shift in time -/
theorem to_tk (w : Oz) : ∀ T, tO (tk 3 T w) = ObsRP.sh T (tO w)
  | 0 => (sh_0 _).symm
  | T + 1 => by
    show tO (ts 3 (tk 3 T w)) = _
    rw [to_ts, to_tk w T, sh_1]

theorem to_app (b : Oz) : ∀ a : Oz, tO (a ++ b) = tO a ++ tO b
  | [] => rfl
  | e :: a => congrArg (fun v => ((e.1.1, e.1.2.1, e.1.2.2.1), e.1.2.2.2, e.2) :: v) (to_app b a)

theorem ok_up (m M : Nat) (h : m ≤ M) (w : Oz) (hw : OkM m w) : OkM M w := fun e he => by
  have q := hw e he
  have k := Nat.succ_le_succ h
  exact ⟨⟨Nat.lt_of_lt_of_le q.1.1 k, Nat.lt_of_lt_of_le q.1.2.1 k, Nat.lt_of_lt_of_le q.1.2.2.1 k, Nat.lt_of_lt_of_le q.1.2.2.2 k⟩, q.2⟩

theorem ok_app (s : St) (b : Oz) (hb : OkS s b) : ∀ a : Oz, OkS s a → OkS s (a ++ b)
  | [], _ => hb
  | e :: a, ha => fun x hx => by
    cases hx with
    | head => exact ha e (List.Mem.head _)
    | tail _ h => exact ok_app s b hb a (oks_tl s e a ha) x h

/-! ## quotients -/

theorem dv (D C Z δ : Q) (h1 : ratO.le ratR.one Z) (hδ : ratO.le ratR.zero δ) (h : ratO.le D (ratR.add (ratR.mul C (ratR.mul Z Z)) δ)) :
    ratO.le (ratR.mul D (ratR.mul (invQ Z) (invQ Z))) (ratR.add C δ) := by
  have i1 := inv_nn Z (ge_pos Z h1)
  have j := UVRec.to_sub ratR ratO _ _ (inv_ab Z h1).1
  have e : ratR.mul Z (invQ Z) = ratR.one := mul_invQ _ (ge_pos _ h1).2
  have p := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i1 i1) (UVRec.to_sub ratR ratO _ _ h)
  have q := ratO.mul_nonneg _ _ hδ j
  have r := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hδ i1) j
  generalize invQ Z = i at *
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (add_nn _ _ p (add_nn _ _ q r)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul C (ratR.mul (ratR.mul Z i) (ratR.mul Z i))) δ) (ratR.neg (ratR.mul D (ratR.mul i i)))) (by lib_ring) ?_
  rw [e]
  lib_ring

/-- eventually -/
def Ev (P : Nat → Prop) : Prop := ∃ M, ∀ i, P (M + i)

theorem ev2 (P R : Nat → Prop) (h : Ev P) (k : Ev R) : Ev (fun q => P q ∧ R q) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := k
  refine ⟨m + m', fun i => ⟨?_, ?_⟩⟩
  · have a := hm (m' + i)
    rw [show m + (m' + i) = m + m' + i by lib_nat] at a
    exact a
  · have a := hm' (m + i)
    rw [show m' + (m + i) = m + m' + i by lib_nat] at a
    exact a

/-- the connected correlation divided by the square of the partition function -/
theorem div_corr (N T1 T2 Z : Sq) (C : Q) (gZ : Ge Z) (h : Le (fun q => ratR.add (ratR.mul (N q) (Z q)) (ratR.neg (ratR.mul (T2 q) (T1 q)))) (cm C (sq Z)))
    (h' : Le (fun q => ratR.neg (ratR.add (ratR.mul (N q) (Z q)) (ratR.neg (ratR.mul (T2 q) (T1 q))))) (cm C (sq Z))) (δ : Q) (hδ : Pos ratR ratO δ) :
    Ev (fun q => ab ratR ratO (ratR.add (qq N Z q) (ratR.neg (ratR.mul (qq T1 Z q) (qq T2 Z q)))) (ratR.add C δ)) := by
  obtain ⟨M, hM⟩ := ev2 (fun q => ratO.le (ratR.add (ratR.mul (N q) (Z q)) (ratR.neg (ratR.mul (T2 q) (T1 q)))) (ratR.add (ratR.mul C (ratR.mul (Z q) (Z q))) δ))
    (fun q => ratO.le (ratR.neg (ratR.add (ratR.mul (N q) (Z q)) (ratR.neg (ratR.mul (T2 q) (T1 q))))) (ratR.add (ratR.mul C (ratR.mul (Z q) (Z q))) δ)) (h δ hδ) (h' δ hδ)
  refine ⟨M, fun i => ?_⟩
  obtain ⟨p, q⟩ := hM i
  have g1 := gZ.ge (M + i)
  have u := dv _ _ _ _ g1 hδ.1 p
  have v := dv _ _ _ _ g1 hδ.1 q
  have e : ratR.mul (Z (M + i)) (invQ (Z (M + i))) = ratR.one := mul_invQ _ (ge_pos _ g1).2
  show ab ratR ratO (ratR.add (ratR.mul (N (M + i)) (invQ (Z (M + i)))) (ratR.neg (ratR.mul (ratR.mul (T1 (M + i)) (invQ (Z (M + i)))) (ratR.mul (T2 (M + i)) (invQ (Z (M + i))))))) _
  generalize N (M + i) = a at *
  generalize T1 (M + i) = b at *
  generalize T2 (M + i) = c at *
  generalize Z (M + i) = z at *
  generalize invQ z = w at *
  have k : ratR.mul (ratR.add (ratR.mul a z) (ratR.neg (ratR.mul c b))) (ratR.mul w w) = ratR.add (ratR.mul a w) (ratR.neg (ratR.mul (ratR.mul b w) (ratR.mul c w))) := by
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul a w) (ratR.mul z w)) (ratR.neg (ratR.mul (ratR.mul b w) (ratR.mul c w)))) (by lib_ring) ?_
    rw [e]
    lib_ring
  constructor
  · rw [← k]
    exact u
  · rw [← k]
    exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) v

/-- a mean is at most 2 at all large orders -/
theorem mo_two (a Z : Sq) (gZ : Ge Z) (h : Le a Z) (h' : Le (fun q => ratR.neg (a q)) Z) : Ev (fun q => ab ratR ratO (qq a Z q) (ratR.add ratR.one ratR.one)) := by
  obtain ⟨M, hM⟩ := ev2 (fun q => ratO.le (a q) (ratR.add (Z q) ratR.one)) (fun q => ratO.le (ratR.neg (a q)) (ratR.add (Z q) ratR.one)) (h _ one_pos) (h' _ one_pos)
  have key : ∀ x z : Q, ratO.le ratR.one z → ratO.le x (ratR.add z ratR.one) → ratO.le (ratR.mul x (invQ z)) (ratR.add ratR.one ratR.one) := fun x z h1 hx => by
    have i1 := inv_nn z (ge_pos z h1)
    have j := UVRec.to_sub ratR ratO _ _ (inv_ab z h1).1
    have e : ratR.mul z (invQ z) = ratR.one := mul_invQ _ (ge_pos _ h1).2
    have p := ratO.mul_nonneg _ _ i1 (UVRec.to_sub ratR ratO _ _ hx)
    generalize invQ z = w at *
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (add_nn _ _ p j) (R2aAbs.leq ratR ratO _ _ ?_)
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul z w) ratR.one) (ratR.neg (ratR.mul x w))) (by lib_ring) ?_
    rw [e]
  refine ⟨M, fun i => ⟨key _ _ (gZ.ge _) (hM i).1, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (key _ _ (gZ.ge _) (hM i).2)⟩⟩
  show ratR.neg (ratR.mul (a (M + i)) (invQ (Z (M + i)))) = ratR.mul (ratR.neg (a (M + i))) (invQ (Z (M + i)))
  generalize a (M + i) = x
  generalize invQ (Z (M + i)) = y
  lib_ring

/-- from the cube to another box -/
theorem comb (x y u v u' v' E C two : Q) (h1 : ab ratR ratO (ratR.add y (ratR.neg x)) E) (h2 : ab ratR ratO (ratR.add y (ratR.neg (ratR.mul u' v'))) C)
    (h3 : ab ratR ratO (ratR.add u' (ratR.neg u)) E) (h4 : ab ratR ratO (ratR.add v' (ratR.neg v)) E) (h5 : ab ratR ratO v' two) (h6 : ab ratR ratO u two) :
    ab ratR ratO (ratR.add x (ratR.neg (ratR.mul u v))) (ratR.add (ratR.add E C) (ratR.add (ratR.mul E two) (ratR.mul two E))) := by
  have a := ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ (GramCorr.flip _ _ _ h1) h2) (ab_add ratR ratO _ _ _ _ (HomPos.ab_mul2 _ _ _ _ h3 h5) (HomPos.ab_mul2 _ _ _ _ h6 h4))
  have e : ratR.add (ratR.add (ratR.add x (ratR.neg y)) (ratR.add y (ratR.neg (ratR.mul u' v')))) (ratR.add (ratR.mul (ratR.add u' (ratR.neg u)) v') (ratR.mul u (ratR.add v' (ratR.neg v)))) =
      ratR.add x (ratR.neg (ratR.mul u v)) := by lib_ring
  rw [e] at a
  exact a

/-! ## the cube -/

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

set_option maxHeartbeats 1000000 in
/-- **the connected correlation in a cube 32 times as large as the scale of the separation** -/
theorem cube_corr (R : Nat) (e : Q) (he : ratO.le ratR.zero e) (h : Lz g (R, R, R, R) e e e e) (H : ∀ i, i < 5 → ratO.le (qx i e) (l 100)) (c m m' M : Nat) (hc : c ≤ m) (hc' : c ≤ m')
    (hX : c ≤ ClosedCyc.dn R 5) (hM : m + 1 + (R + R + 1 + 1) + c ≤ M) (hMX : M ≤ ClosedCyc.dn R 5) (hn : t1 (dd (ClosedCyc.dn R 5)) = m + (R + R + 1) + 1 + (m' + (R + R + 1) + 1) + 1)
    (w1 w2 : Oz) (h1 : OkM c w1) (h2 : OkM c w2) (δ : Q) (hδ : Pos ratR ratO δ) :
    Ev (fun q => ab ratR ratO (ratR.add (mo g (sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5)) (w1 ++ tk 3 (m + 1 + (R + R + 1 + 1)) w2) q)
      (ratR.neg (ratR.mul (mo g (sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5)) w1 q) (mo g (sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5), sd (ClosedCyc.dn R 5)) w2 q)))) (ratR.add (ratR.mul (l 184000) (qx 4 e)) δ)) := by
  have S := spread g hg R e he h 5 H
  generalize ClosedCyc.dn R 5 = X at *
  have pn : ∀ n q, An (sd X, sd X, sd X) g s0 n q = PF (sd X, sd X, sd X, n + 1) F0 (b2 g) q := fun n q => pn_0 q (sd X, sd X, sd X) n g
  have A : Le (sq (An (sd X, sd X, sd X) g s0 (t1 R))) (cm (ratR.add ratR.one (qx 5 e)) (An (sd X, sd X, sd X) g s0 (t2 R))) :=
    le_cg _ _ _ _ (fun q => congrArg (fun x => ratR.mul x x) (pn (dd R) q).symm) (fun q => congrArg (ratR.mul (o1 (qx 5 e))) (pn (dd (dd R)) q).symm) S.l3
  have y0 := qx_nn e he 5
  have cX : ∀ a, a ≤ X → a < sd X := fun a ha => ObsCube.ms a X ha
  have o1' := ObsRPSum.ok_up (sd X, sd X, sd X) c m hc _ (ok_tO (sd X, sd X, sd X) c (cX _ hX) (cX _ hX) (cX _ hX) w1 h1)
  have o2' := ObsRPSum.ok_up (sd X, sd X, sd X) c m' hc' _ (ok_tO (sd X, sd X, sd X) c (cX _ hX) (cX _ hX) (cX _ hX) w2 h2)
  have B := corr_box (sd X, sd X, sd X) g s0 hg s0_ab ⟨sd_big _, sd_big _, sd_big _⟩ m m' R R (dd X) (tO w1) (tO w2) o1' o2' hn (R + m + m' + 3) (R + m + m' + 3) (by lib_nat) (by lib_nat) _ _ y0 y0 A A
  have nb : ClosedStep.Nb (sq (An (sd X, sd X, sd X) g s0 (t1 (dd X)))) :=
    ClosedStep.nb_sq _ ⟨an_bd (sd X, sd X, sd X) g s0 hg s0_ab _, fun q => ratO.le_trans _ _ _ one_nn (SideLim.an_ge (sd X, sd X, sd X) g s0 ⟨sd_big _, sd_big _, sd_big _⟩ _ q)⟩
  have W := ClosedStep.cm_mono _ _ (num (qx 4 e) (qx_nn e he 4) (H 4 (Nat.lt_succ_self 4))) _ nb
  -- the lists
  have cM : c ≤ M := Nat.le_trans (Nat.le_add_left c _) hM
  have k1 := ok_up c M cM w1 h1
  have k2 := ok_up c M cM w2 h2
  have k3 : OkM M (tk 3 (m + 1 + (R + R + 1 + 1)) w2) := ok_up _ M (by
    rw [Nat.add_comm c]
    exact hM) _ (tk_ok c 3 w2 h2 (m + 1 + (R + R + 1 + 1)))
  have k4 : OkM M (w1 ++ tk 3 (m + 1 + (R + R + 1 + 1)) w2) := ok_app _ _ k3 w1 k1
  have sX := sm_sd M X X X X hMX hMX hMX hMX
  have q1 := fun w (hw : OkM M w) q => k_o g (sd X, sd X, sd X) (t1 (dd X)) w (sm_ok M _ sX w hw) q
  have mg : ObsRP.mg m (R + R + 1) (tO w1) (tO w2) = tO (w1 ++ tk 3 (m + 1 + (R + R + 1 + 1)) w2) := by
    rw [to_app, to_tk]
    rfl
  have D : ∀ q, Dc (sd X, sd X, sd X) g s0 m R (t1 (dd X)) (tO w1) (tO w2) q =
      ratR.add (ratR.mul (qo (sd X, sd X, sd X, sd X) (sg F0) (b2 g) (w1 ++ tk 3 (m + 1 + (R + R + 1 + 1)) w2) q) (PF (sd X, sd X, sd X, sd X) F0 (b2 g) q))
        (ratR.neg (ratR.mul (qo (sd X, sd X, sd X, sd X) (sg F0) (b2 g) w2 q) (qo (sd X, sd X, sd X, sd X) (sg F0) (b2 g) w1 q))) := fun q => by
    unfold Dc
    rw [mg, q1 _ k4 q, q1 _ k1 q, q1 _ k2 q, pn]
    rfl
  have Z2 : ∀ q, cm (ratR.mul (l 184000) (qx 4 e)) (sq (An (sd X, sd X, sd X) g s0 (t1 (dd X)))) q = cm (ratR.mul (l 184000) (qx 4 e)) (sq (PF (sd X, sd X, sd X, sd X) F0 (b2 g))) q := fun q =>
    congrArg (fun x => ratR.mul (ratR.mul (l 184000) (qx 4 e)) (ratR.mul x x)) (pn (t1 (dd X)) q)
  exact div_corr _ _ _ _ _ (pf_ge g hg X X X X) (le_cg _ _ _ _ D Z2 (le_tran _ _ _ B.1 W)) (le_cg _ _ _ _ (fun q => congrArg ratR.neg (D q)) Z2 (le_tran _ _ _ B.2 W)) δ hδ

end

/-! ## all shapes -/

/-- the constants -/
theorem const (j : Nat) (δ d : Q) (e : ratR.add (ratR.add (ratR.add d d) (ratR.add d d)) (ratR.add (ratR.add d d) (ratR.add d d)) = δ) (hd : ratO.le ratR.zero d) :
    ratO.le (ratR.add (ratR.add (ratR.add (ratR.mul (l 420000) (ep (j + 10))) d) (ratR.add (ratR.mul (l 184000) (qx 4 (ep (j + 5)))) d))
        (ratR.add (ratR.mul (ratR.add (ratR.mul (l 420000) (ep (j + 10))) d) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (l 420000) (ep (j + 10))) d))))
      (ratR.add (ratR.mul (l 940000000) (ep (j + 5))) δ) := by
  have s : ratO.le (ep (j + 10)) (ep (j + 5)) := ep_an (j + 5) 5
  have p0 := ep_nn (j + 5)
  have N : ratO.le (ratR.add (ratR.mul (l 184000) (ratR.mul (l 84450) (ratR.mul (l 84450) (ratR.mul (l 84450) (l 84450))))) (ratR.add (l 420000) (ratR.add (ratR.add (l 420000) (l 420000)) (ratR.add (l 420000) (l 420000))))) (l 940000000) :=
    le_dec (.add (.mul (.l 184000) (.mul (.l 84450) (.mul (.l 84450) (.mul (.l 84450) (.l 84450))))) (.add (.l 420000) (.add (.add (.l 420000) (.l 420000)) (.add (.l 420000) (.l 420000))))) (.l 940000000) (by decide +kernel)
  have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ N) p0
  have b0 := ratO.mul_nonneg _ _ (lnn 420000) (UVRec.to_sub ratR ratO _ _ s)
  have b1 := LimLe.add_nn _ _ b0 b0
  have b := LimLe.add_nn _ _ b0 (LimLe.add_nn _ _ b1 b1)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ a b) (LimLe.add_nn _ _ hd hd)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [← e]
  show _ = ratR.add _ (ratR.neg (ratR.add (ratR.add _ (ratR.add (ratR.mul (l 184000) (ratR.mul (l 84450) (ratR.mul (l 84450) (ratR.mul (l 84450) (ratR.mul (l 84450) (ep (j + 5))))))) d)) _))
  generalize ep (j + 5) = x
  generalize ep (j + 10) = y
  generalize l 420000 = u
  generalize l 184000 = v
  generalize l 84450 = w
  generalize l 940000000 = z
  lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- **exponential clustering after a closed box, in boxes of all shapes** -/
theorem clust (n r : Nat) (hr : r = Mj n) (h : Start g (r, r, r, r)) (j c T : Nat) (hT : Mj c + (Mj (n + (j + 5)) + Mj (n + (j + 5)) + 3) ≤ T) (hT' : T + Mj c ≤ Mj (n + (j + 8)))
    (w1 w2 : Oz) (h1 : OkM (Mj c) w1) (h2 : OkM (Mj c) w2) (δ : Q) (hδ : Pos ratR ratO δ) (n0 n1 n2 n3 : Nat) :
    Ev (fun q => ab ratR ratO (ratR.add (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) n0 n1 n2 n3) (w1 ++ tk 3 T w2) q)
      (ratR.neg (ratR.mul (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) n0 n1 n2 n3) w1 q) (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) n0 n1 n2 n3) w2 q)))) (ratR.add (ratR.mul (l 940000000) (ep (j + 5))) δ)) := by
  obtain ⟨d1, hd1, e1⟩ := half δ hδ
  obtain ⟨d2, hd2, e2⟩ := half d1 hd1
  obtain ⟨d, hd, e3⟩ := half d2 hd2
  have ed : ratR.add (ratR.add (ratR.add d d) (ratR.add d d)) (ratR.add (ratR.add d d) (ratR.add d d)) = δ := by rw [e3, e2, e1]
  -- the scales
  have rR : ClosedCyc.dn r (j + 5) = Mj (n + (j + 5)) := by rw [hr, dn_mj]
  have rX : ClosedCyc.dn r (j + 10) = Mj (n + (j + 10)) := by rw [hr, dn_mj]
  have L := exp_loss g hg r h (j + 5)
  rw [rR] at L
  have X5 : ClosedCyc.dn (Mj (n + (j + 5))) 5 = ClosedCyc.dn r (j + 10) := by
    rw [rX, dn_mj]
    exact congrArg Mj (Nat.add_assoc n (j + 5) 5)
  have M8 : Mj (n + (j + 8)) = 8 * Mj (n + (j + 5)) + 7 := by
    show dd (dd (dd (Mj (n + (j + 5))))) = _
    generalize Mj (n + (j + 5)) = y
    show y + y + 1 + (y + y + 1) + 1 + (y + y + 1 + (y + y + 1) + 1) + 1 = 8 * y + 7
    lib_nat
  have XM : ∀ y, ClosedCyc.dn y 5 = 32 * y + 31 := fun y => by
    show dd (dd (dd (dd (dd y)))) = _
    have a : ∀ z, dd z = 2 * z + 1 := fun z => by
      show z + z + 1 = _
      lib_nat
    rw [a, a, a, a, a]
    lib_nat
  have m8X : Mj (n + (j + 8)) ≤ ClosedCyc.dn r (j + 10) := by
    rw [rX]
    exact mj_le (n + (j + 8)) 2
  have cM : Mj c ≤ Mj (n + (j + 8)) := Nat.le_trans (Nat.le_add_left _ _) hT'
  -- the free times
  obtain ⟨d5, hd5⟩ := LibNatSub.le_ex hT
  obtain ⟨d6, hd6⟩ := LibNatSub.le_ex hT'
  have hm : T = Mj c + d5 + 1 + (Mj (n + (j + 5)) + Mj (n + (j + 5)) + 1 + 1) := by
    rw [hd5]
    lib_nat
  have C := cube_corr g hg (Mj (n + (j + 5))) (ep (j + 5)) (ep_nn _) L (small j) (Mj c) (Mj c + d5) (118 * Mj (n + (j + 5)) + 118 + Mj c + d6) (Mj (n + (j + 8)))
    (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left (Mj c) _) (Nat.le_add_right _ d6)) (by
      rw [X5]
      exact Nat.le_trans cM m8X) (by
      rw [← hm]
      exact hT') (by
      rw [X5]
      exact m8X) (by
      have q : T + Mj c + d6 = 8 * Mj (n + (j + 5)) + 7 := hd6.symm.trans M8
      rw [hd5] at q
      rw [XM]
      revert q
      generalize Mj (n + (j + 5)) = y
      generalize Mj c = z
      intro q
      show (32 * y + 31 + (32 * y + 31) + 1) + (32 * y + 31 + (32 * y + 31) + 1) + 1 = _
      have k : z + d5 + (118 * y + 118 + z + d6) + (4 * y + 5) = z + (y + y + 3) + d5 + z + d6 + (120 * y + 120) := by lib_nat
      rw [show z + d5 + (y + y + 1) + 1 + (118 * y + 118 + z + d6 + (y + y + 1) + 1) + 1 = z + d5 + (118 * y + 118 + z + d6) + (4 * y + 5) by lib_nat, k, q]
      lib_nat) w1 w2 h1 h2 d hd
  rw [← hm, X5] at C
  -- the other box
  have mv := obs_cube g hg (n + (j + 8)) n r hr h (j + 7) 0 (by lib_nat) n0 n1 n2 n3
  have K1 := ok_up _ _ cM w1 h1
  have K2 := ok_up _ _ cM w2 h2
  have K3 : OkM (Mj (n + (j + 8))) (tk 3 T w2) := ok_up _ _ (by
    rw [Nat.add_comm (Mj c)]
    exact hT') _ (tk_ok (Mj c) 3 w2 h2 T)
  have K4 := ok_app _ _ K3 w1 K1
  have gA := pf_ge g hg (ClosedCyc.dn r (j + 10)) (ClosedCyc.dn r (j + 10)) (ClosedCyc.dn r (j + 10)) (ClosedCyc.dn r (j + 10))
  have gB := pf_ge g hg (ClosedCyc.dn (ClosedCyc.dn r (j + 10)) n0) (ClosedCyc.dn (ClosedCyc.dn r (j + 10)) n1) (ClosedCyc.dn (ClosedCyc.dn r (j + 10)) n2) (ClosedCyc.dn (ClosedCyc.dn r (j + 10)) n3)
  have up : ∀ i, Mj (n + (j + 8)) ≤ ClosedCyc.dn (ClosedCyc.dn r (j + 10)) i := fun i => ObsShape.dn_le _ i _ m8X
  have F : ∀ w, OkM (Mj (n + (j + 8))) w → Ev (fun q => ab ratR ratO (ratR.add (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) 0 0 0 0) w q) (ratR.neg (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) n0 n1 n2 n3) w q)))
      (ratR.add (ratR.mul (l 420000) (ep (j + 10))) d)) := fun w hw => me_q _ _ _ _ _ gA gB (mv w hw) d hd
  have b1 := bo_all g hg (Mj (n + (j + 8))) _ _ _ _ m8X m8X m8X m8X w2 K2
  have b2' := bo_all g hg (Mj (n + (j + 8))) _ _ _ _ (up n0) (up n1) (up n2) (up n3) w1 K1
  have t1' : Ev (fun q => ab ratR ratO (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) 0 0 0 0) w2 q) (ratR.add ratR.one ratR.one)) := mo_two _ _ gA b1.1 b1.2
  have t2' : Ev (fun q => ab ratR ratO (mo g (ShapeLim.sh (ClosedCyc.dn r (j + 10)) n0 n1 n2 n3) w1 q) (ratR.add ratR.one ratR.one)) := mo_two _ _ gB b2'.1 b2'.2
  obtain ⟨M, hM⟩ := ev2 _ _ (ev2 _ _ (F _ K4) C) (ev2 _ _ (ev2 _ _ (F w1 K1) (F w2 K2)) (ev2 _ _ t1' t2'))
  refine ⟨M, fun i => ?_⟩
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, f5, f6⟩ := hM i
  exact RadMom.ab_le ratR ratO _ _ _ (comb _ _ _ _ _ _ _ _ _ f1 f2 f3 f4 f5 f6) (const j δ d ed hd.1)

end

/-- **small β, no further hypothesis** -/
theorem clust_small : ∃ G0, Pos ratR ratO G0 ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ n, ∀ j c T, Mj c + (Mj (n + (j + 5)) + Mj (n + (j + 5)) + 3) ≤ T → T + Mj c ≤ Mj (n + (j + 8)) →
    ∀ w1 w2, OkM (Mj c) w1 → OkM (Mj c) w2 → ∀ δ, Pos ratR ratO δ → ∀ n0 n1 n2 n3,
    Ev (fun q => ab ratR ratO (ratR.add (mo g (ShapeLim.sh (ClosedCyc.dn (Mj n) (j + 10)) n0 n1 n2 n3) (w1 ++ tk 3 T w2) q)
      (ratR.neg (ratR.mul (mo g (ShapeLim.sh (ClosedCyc.dn (Mj n) (j + 10)) n0 n1 n2 n3) w1 q) (mo g (ShapeLim.sh (ClosedCyc.dn (Mj n) (j + 10)) n0 n1 n2 n3) w2 q)))) (ratR.add (ratR.mul (l 940000000) (ep (j + 5))) δ)) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  refine ⟨G0, p0, fun g hg hl => ?_⟩
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k (h g hg hl)
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  have er := MeanLim.sd_inj _ _ (e5.trans (MeanLim.mj_pow (k + 5)).symm)
  rw [er] at s
  exact ⟨k + 5, fun j c T hT hT' w1 w2 h1 h2 δ hδ a0 a1 a2 a3 => clust g hg (k + 5) _ rfl s j c T hT hT' w1 w2 h1 h2 δ hδ a0 a1 a2 a3⟩

end ObsClu

#print axioms ObsClu.spread
#print axioms ObsClu.small
#print axioms ObsClu.cube_corr
#print axioms ObsClu.clust
#print axioms ObsClu.clust_small
