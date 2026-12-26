/-
  ym/InPlane — T45, CL1-b3 step 4b and CL3, route (1), step 19: the mean of a time plaquette under the doubling of the time, in the box.
  T = 2^(j+2) time steps, A, B, H the partition functions with T, 2T and T/2 steps, a and c the insertions of the plaquette in the plane
  (μ, 3) at the time 0 with T and 2T steps.
    tp_tr     the inequality of ym/InsPow for the normalised traces, at every order of truncation
    tp_eps    **if H² ≤ u A and A² ≤ (1 + ε) B then (a A − c)^(T/2) ≤ u ε^(T/2 − 2) (A²)^(T/2)**
  So the change of the mean, (a A − c) / A², is at most u^(2/T) ε^(1 − 4/T) in absolute value, for every coupling and all space sides, with
  no constant depending on the volume.  With ym/InsSwap the doubling of a side is now treated for all planes.  The inequalities are those
  of the limits of the truncation; the bounds of the loss are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TimeIns
import ym.InsPow
import ym.PairBox

namespace InPlane

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos SliceKer LatKer BoxKer StepAct TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistBox (St pls)
open RadMom (ab ab_add)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open PlaqMean (qp)
open BoxDbl (b2 Vm An ta' ta_cl an_bd vsy pr_pos cf_pos eq_ref bd_const)
open ClosedStep (cm sq Nb le_cg cm_le)
open TimeDecay (pw pw_nn)
open WedgeConv (Mj pw_R p_mul p_nn Gk gk_nn)
open TimeIns (ita tins_cl Wm tz tz_lt p_mem)
open PairBox (t1 t2)

/-! ## limits of products -/

/-- nonnegative, and bounded for large orders -/
structure Eb (x : Sq) : Prop where
  nn : ∀ m, ratO.le ratR.zero (x m)
  bd : ∃ B, ratO.le ratR.zero B ∧ ∃ k, ∀ i, ab ratR ratO (x (k + i)) B

theorem eb_cl (x w : Sq) (h : Eq2 x w) (hw : Bd w) (hx : ∀ m, ratO.le ratR.zero (x m)) : Eb x := by
  obtain ⟨B, B0, hB⟩ := hw
  obtain ⟨k, hk⟩ := h ratR.one one_pos
  refine ⟨hx, ratR.add ratR.one B, add_nn _ _ one_nn B0, k, fun i => ?_⟩
  have q := ab_add ratR ratO _ _ _ _ (hk i) (hB (k + i))
  rw [show ratR.add (ratR.add (x (k + i)) (ratR.neg (w (k + i)))) (w (k + i)) = x (k + i) by lib_ring] at q
  exact q

theorem eb_mul (x y : Sq) (hx : Eb x) (hy : Eb y) : Eb (fun m => ratR.mul (x m) (y m)) := by
  obtain ⟨B, B0, k, hk⟩ := hx.bd
  obtain ⟨C, C0, l, hl⟩ := hy.bd
  refine ⟨fun m => ratO.mul_nonneg _ _ (hx.nn m) (hy.nn m), ratR.mul B C, ratO.mul_nonneg _ _ B0 C0, k + l, fun i => ?_⟩
  have p := hk (l + i)
  have q := hl (k + i)
  rw [← (two_ix k l i).1] at p
  rw [← (two_ix k l i).2] at q
  exact ab_mul2 _ _ _ _ p q

theorem eb_nb (x : Sq) (h : Nb x) : Eb x := by
  obtain ⟨B, B0, hB⟩ := h.bd
  exact ⟨h.nn, B, B0, 0, fun i => hB (0 + i)⟩

/-- a factor bounded for large orders -/
theorem le_mulE (a b c : Sq) (hc : Eb c) (h : Le a b) : Le (fun m => ratR.mul (c m) (a m)) (fun m => ratR.mul (c m) (b m)) := fun δ hδ => by
  obtain ⟨B, B0, k, hk⟩ := hc.bd
  have s : Le (fun i => a (k + i)) (fun i => b (k + i)) := fun e he => by
    obtain ⟨m, hm⟩ := h e he
    refine ⟨m, fun i => ?_⟩
    have q := hm (k + i)
    rw [show m + (k + i) = k + (m + i) by lib_nat] at q
    exact q
  obtain ⟨m, hm⟩ := le_mul _ _ (fun i => c (k + i)) ⟨B, B0, hk⟩ (fun i => hc.nn _) s δ hδ
  refine ⟨k + m, fun i => ?_⟩
  rw [show k + m + i = k + (m + i) by lib_nat]
  exact hm i

theorem le_two (x y z w : Sq) (hx : Eb x) (hw : Eb w) (h : Le x y) (k : Le z w) : Le (fun m => ratR.mul (x m) (z m)) (fun m => ratR.mul (y m) (w m)) :=
  le_tran _ _ _ (le_mulE _ _ x hx k) (le_cg _ _ _ _ (fun m => ratR.mul_comm (w m) (x m)) (fun m => ratR.mul_comm (w m) (y m)) (le_mulE _ _ w hw h))

theorem eb_pR (x : Sq) (hx : Eb x) : ∀ n, Eb (fun m => pwR ratR (x m) n)
  | 0 => ⟨fun _ => one_nn, ratR.one, one_nn, 0, fun _ => ab_self _ one_nn⟩
  | n + 1 => eb_mul _ x (eb_pR x hx n) hx

theorem le_pR (x y : Sq) (hx : Eb x) (hy : Eb y) (h : Le x y) : ∀ n, Le (fun m => pwR ratR (x m) n) (fun m => pwR ratR (y m) n)
  | 0 => le_ref _
  | n + 1 => le_two _ _ x y (eb_pR x hx n) hy (le_pR x y hx hy h n) h

theorem bd_pw (z : Sq) (hz : Bd z) : ∀ j, Bd (fun m => pw (z m) j)
  | 0 => hz
  | j + 1 => bd_mul _ _ (bd_pw z hz j) (bd_pw z hz j)

theorem pw_cl (x z : Sq) (h : Eq2 x z) (hz : Bd z) : ∀ j, Eq2 (fun m => pw (x m) j) (fun m => pw (z m) j)
  | 0 => h
  | j + 1 => mul_cl _ _ _ _ (pw_cl x z h hz j) (pw_cl x z h hz j) (bd_pw z hz j) (bd_pw z hz j)

theorem neg_cl (x z : Sq) (h : Eq2 x z) : Eq2 (fun m => ratR.neg (x m)) (fun m => ratR.neg (z m)) := fun δ hδ => by
  obtain ⟨k, hk⟩ := h δ hδ
  refine ⟨k, fun i => ?_⟩
  rw [show ratR.add (ratR.neg (x (k + i))) (ratR.neg (ratR.neg (z (k + i)))) = ratR.neg (ratR.add (x (k + i)) (ratR.neg (z (k + i)))) by lib_ring]
  exact ab_neg _ _ (hk i)

theorem bd_neg (z : Sq) (hz : Bd z) : Bd (fun m => ratR.neg (z m)) := by
  obtain ⟨B, B0, hB⟩ := hz
  exact ⟨B, B0, fun m => ab_neg _ _ (hB m)⟩

/-! ## the normalisation -/

/-- both sides have the same degree -/
theorem scale (h P x z w y v : Q) (e : P = ratR.mul h h) (j : Nat)
    (q : ratO.le (pw (ratR.add (ratR.mul x z) (ratR.neg w)) (j + 1)) (ratR.mul (ratR.mul (ratR.mul y y) (ratR.mul z (ratR.mul z z)))
      (ratR.mul (pwR ratR (ratR.add (ratR.mul z z) (ratR.neg v)) (Mj j)) (pwR ratR (ratR.add (ratR.mul z z) (ratR.neg v)) (Mj j))))) :
    ratO.le (pw (ratR.add (ratR.mul (ratR.mul P x) (ratR.mul P z)) (ratR.neg (ratR.mul (ratR.mul P P) w))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul h y) (ratR.mul h y)) (ratR.mul (ratR.mul P z) (ratR.mul (ratR.mul P z) (ratR.mul P z))))
        (ratR.mul (pwR ratR (ratR.add (ratR.mul (ratR.mul P z) (ratR.mul P z)) (ratR.neg (ratR.mul (ratR.mul P P) v))) (Mj j))
          (pwR ratR (ratR.add (ratR.mul (ratR.mul P z) (ratR.mul P z)) (ratR.neg (ratR.mul (ratR.mul P P) v))) (Mj j)))) := by
  have r := LimLe.le_mulr _ _ _ (pw_nn _ (SphPos.sq0 P) (j + 1)) q
  rw [← OpPow.pw_mul] at r
  rw [show ratR.add (ratR.mul (ratR.mul P x) (ratR.mul P z)) (ratR.neg (ratR.mul (ratR.mul P P) w)) = ratR.mul (ratR.mul P P) (ratR.add (ratR.mul x z) (ratR.neg w)) by lib_ring,
    show ratR.add (ratR.mul (ratR.mul P z) (ratR.mul P z)) (ratR.neg (ratR.mul (ratR.mul P P) v)) = ratR.mul (ratR.mul P P) (ratR.add (ratR.mul z z) (ratR.neg v)) by lib_ring, p_mul]
  refine ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ ?_)
  have pc : pw (ratR.mul P P) (j + 1) = ratR.mul (ratR.mul (pwR ratR (ratR.mul P P) (Mj j)) (ratR.mul P P)) (ratR.mul (pwR ratR (ratR.mul P P) (Mj j)) (ratR.mul P P)) := by
    show ratR.mul (pw (ratR.mul P P) j) (pw (ratR.mul P P) j) = _
    rw [pw_R]
    rfl
  rw [pc]
  generalize pwR ratR (ratR.mul P P) (Mj j) = a
  generalize pwR ratR (ratR.add (ratR.mul z z) (ratR.neg v)) (Mj j) = b
  rw [show ratR.mul (ratR.mul (ratR.mul a (ratR.mul P P)) (ratR.mul a (ratR.mul P P))) (ratR.mul (ratR.mul (ratR.mul y y) (ratR.mul z (ratR.mul z z))) (ratR.mul b b)) =
    ratR.mul P (ratR.mul (ratR.mul (ratR.mul (ratR.mul a (ratR.mul P P)) (ratR.mul a P)) (ratR.mul (ratR.mul y y) (ratR.mul z (ratR.mul z z)))) (ratR.mul b b)) by lib_ring]
  refine (congrArg (fun t => ratR.mul t _) e).trans ?_
  lib_ring

/-! ## the box -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the insertion of the time plaquette over the link (z, μ) in the box with t + 1 steps -/
abbrev qt (t : Nat) (z : Tr) (μ : Nat) : Sq := qp (bx L t) (sg4 L σ (fun _ => no)) (b2 g) (z4 z 0) (μ, 3)

/-- A² − B at the level of the traces -/
abbrev dT (b : Nat) : Sq := fun m => ratR.add (ratR.mul (ta' L g σ (t1 b) m) (ta' L g σ (t1 b) m)) (ratR.neg (ta' L g σ (t2 b) m))

theorem pr_two (c : Q) (n : Nat) : pr (fun _ => c) (t1 n + 1) = ratR.mul (pr (fun _ => c) (n + 1)) (pr (fun _ => c) (n + 1)) := by
  rw [show t1 n + 1 = n + 1 + (n + 1) by
    show n + n + 1 + 1 = _
    lib_nat, pr_add]

theorem ta_nn (n m : Nat) : ratO.le ratR.zero (ta' L g σ (t1 n) m) :=
  ratO.mul_nonneg _ _ (pr_pos _ (cf_pos (od m)) _).1 (GramCorr.tr_nn (Sl L) _ (GramCorr.gr_kp _ _ (vsy L g σ m) n))

theorem dt_nn (b m : Nat) : ratO.le ratR.zero (dT L g σ b m) := by
  have q := ratO.mul_nonneg _ _ (SphPos.sq0 (pr (fun _ => cfQ (od m)) (t1 b + 1))) (gk_nn (Sl L) (Vm L g σ m) (vsy L g σ m) b b)
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
  unfold dT ta' Gk
  rw [pr_two _ (t1 b)]
  show ratR.mul _ (ratR.add (ratR.mul (tr (Sl L) (kp (Sl L) (Vm L g σ m) (t1 b))) (tr (Sl L) (kp (Sl L) (Vm L g σ m) (t1 b)))) (ratR.neg (tr (Sl L) (kp (Sl L) (Vm L g σ m) (t2 b))))) = _
  generalize pr (fun _ => cfQ (od m)) (t1 b + 1) = p
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ m) (t1 b)) = x
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ m) (t2 b)) = y
  lib_ring

/-- **the normalised traces** -/
theorem tp_tr (j b : Nat) (hb : b = t1 (Mj j)) (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) (m : Nat) :
    ratO.le (pw (ratR.add (ratR.mul (ita L (b + b) g σ z μ m) (ta' L g σ (t1 b) m)) (ratR.neg (ita L (t1 b + t1 b) g σ z μ m))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (ta' L g σ b m) (ta' L g σ b m)) (ratR.mul (ta' L g σ (t1 b) m) (ratR.mul (ta' L g σ (t1 b) m) (ta' L g σ (t1 b) m))))
        (ratR.mul (pwR ratR (dT L g σ b m) (Mj j)) (pwR ratR (dT L g σ b m) (Mj j)))) := by
  have q := InsPow.ins_bd2 (Sl L) (Vm L g σ m) (Wm L g σ m z μ) (vsy L g σ m)
    (StepIns.kw_sy _ _ (od m) g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) (tz L z μ) (tz_lt L z hz μ hμ))
    (StepIns.kw_dom _ _ (od m) g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) m rfl (tz L z μ) (tz_lt L z hz μ hμ)) j b hb
  have s := scale (pr (fun _ => cfQ (od m)) (b + 1)) (pr (fun _ => cfQ (od m)) (t1 b + 1)) _ _ _ _ _ (pr_two _ b) j q
  unfold dT ita ta'
  rw [pr_two _ (t1 b)]
  exact s

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)
include hg hσ

theorem dt_cl (b : Nat) : Eq2 (dT L g σ b) (fun m => ratR.add (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) (ratR.neg (An L g σ (t2 b) m))) :=
  add_cl _ _ _ _ (mul_cl _ _ _ _ (ta_cl L g σ hg hσ _) (ta_cl L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _)) (neg_cl _ _ (ta_cl L g σ hg hσ _))

/-- **the mean of a time plaquette under the doubling of the time** -/
theorem tp_eps (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (j b : Nat) (hb : b = t1 (Mj j)) (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) (u ε : Q) (hε : ratO.le ratR.zero ε)
    (hu : ratO.le ratR.zero u) (hH : Le (sq (An L g σ b)) (cm u (An L g σ (t1 b)))) (hA : Le (sq (An L g σ (t1 b))) (cm (ratR.add ratR.one ε) (An L g σ (t2 b)))) :
    Le (fun m => pw (ratR.add (ratR.mul (qt L g σ (t1 b) z μ m) (An L g σ (t1 b) m)) (ratR.neg (qt L g σ (t2 b) z μ m))) (j + 1))
      (cm (ratR.mul u (ratR.mul (pwR ratR ε (Mj j)) (pwR ratR ε (Mj j)))) (fun m => pw (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) (j + 1))) := by
  have tc := ta_cl L g σ hg hσ
  have bn := an_bd L g σ hg hσ
  have bq : ∀ t, Bd (qt L g σ t z μ) := fun t => PairBox.qp_bd (bx L t) (sg4 L σ (fun _ => no)) (BoxDbl.sg4_ab L σ hσ _) (b2 g) (BoxDbl.b2_nn g hg) (z4 z 0) ⟨hz.1, hz.2.1, hz.2.2, Nat.succ_pos _⟩ (μ, 3) (p_mem μ hμ)
  have c1 : Eq2 (ita L (b + b) g σ z μ) (qt L g σ (t1 b) z μ) := tins_cl L (b + b) g σ hg hσ z hz μ hμ
  have c2 : Eq2 (ita L (t1 b + t1 b) g σ z μ) (qt L g σ (t2 b) z μ) := tins_cl L (t1 b + t1 b) g σ hg hσ z hz μ hμ
  have cD := add_cl _ _ _ _ (mul_cl _ _ _ _ c1 (tc (t1 b)) (bq _) (bn _)) (neg_cl _ _ c2)
  have bD := bd_add _ _ (bd_mul _ _ (bq (t1 b)) (bn (t1 b))) (bd_neg _ (bq (t2 b)))
  have l1 := eq_ge _ _ (pw_cl _ _ cD bD (j + 1))
  have l2 := le_of _ _ (tp_tr L g σ j b hb z hz μ hμ)
  refine le_tran _ _ _ l1 (le_tran _ _ _ l2 ?_)
  have an0 : ∀ n m, ratO.le ratR.zero (An L g σ (n + 1) m) := fun n m => ratO.le_trans _ _ _ one_nn (SideLim.an_ge L g σ hL n m)
  have eA : Eb (An L g σ (t1 b)) := eb_nb _ ⟨bn _, an0 (b + b)⟩
  have eT : Eb (ta' L g σ (t1 b)) := eb_cl _ _ (tc _) (bn _) (ta_nn L g σ b)
  have eY : Eb (ta' L g σ b) := eb_cl _ _ (tc _) (bn _) (by rw [hb]; exact ta_nn L g σ (Mj j))
  have dB : Bd (fun m => ratR.add (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) (ratR.neg (An L g σ (t2 b) m))) := bd_add _ _ (bd_mul _ _ (bn _) (bn _)) (bd_neg _ (bn _))
  have eD : Eb (dT L g σ b) := eb_cl _ _ (dt_cl L g σ hg hσ b) dB (dt_nn L g σ b)
  have eAA := eb_mul _ _ eA eA
  have eC : Eb (cm ε (fun m => ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m))) := eb_nb _ (ClosedStep.nb_cm ε hε _ ⟨bd_mul _ _ (bn _) (bn _), eAA.nn⟩)
  -- the loss
  have dl : Le (dT L g σ b) (cm ε (fun m => ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m))) := by
    refine le_tran _ _ _ (eq_le _ _ (dt_cl L g σ hg hσ b)) (le_tran _ (cm ε (An L g σ (t2 b))) _ ?_ (cm_le ε hε _ _ (BoxDbl.an_dbl L g σ hg hσ b)))
    refine le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) (le_add _ _ _ _ hA (le_ref (fun m => ratR.neg (An L g σ (t2 b) m))))
    show ratR.add (ratR.mul (ratR.add ratR.one ε) (An L g σ (t2 b) m)) (ratR.neg (An L g σ (t2 b) m)) = ratR.mul ε (An L g σ (t2 b) m)
    generalize An L g σ (t2 b) m = x
    lib_ring
  have p1 : Le (fun m => ratR.mul (ta' L g σ b m) (ta' L g σ b m)) (cm u (An L g σ (t1 b))) := le_tran _ _ _ (eq_le _ _ (mul_cl _ _ _ _ (tc b) (tc b) (bn b) (bn b))) hH
  have p2 := eq_le _ _ (tc (t1 b))
  have p3 := le_two _ _ _ _ eT eAA p2 (le_two _ _ _ _ eT eA p2 p2)
  have pd := le_pR _ _ eD eC dl (Mj j)
  have eQ := eb_pR _ eD (Mj j)
  have eR := eb_pR _ eC (Mj j)
  have pf := le_two _ _ _ _ (eb_mul _ _ (eb_mul _ _ eY eY) (eb_mul _ _ eT (eb_mul _ _ eT eT))) (eb_mul _ _ eR eR)
    (le_two _ _ _ _ (eb_mul _ _ eY eY) (eb_mul _ _ eA eAA) p1 p3) (le_two _ _ _ _ eQ eR pd pd)
  refine le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) pf
  show ratR.mul (ratR.mul (ratR.mul u (An L g σ (t1 b) m)) (ratR.mul (An L g σ (t1 b) m) (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m))))
      (ratR.mul (pwR ratR (ratR.mul ε (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m))) (Mj j)) (pwR ratR (ratR.mul ε (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m))) (Mj j))) =
    ratR.mul (ratR.mul u (ratR.mul (pwR ratR ε (Mj j)) (pwR ratR ε (Mj j)))) (ratR.mul (pw (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) j) (pw (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) j))
  rw [p_mul, pw_R]
  show _ = ratR.mul _ (ratR.mul (ratR.mul (pwR ratR (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) (Mj j)) (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)))
    (ratR.mul (pwR ratR (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) (Mj j)) (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m))))
  generalize pwR ratR (ratR.mul (An L g σ (t1 b) m) (An L g σ (t1 b) m)) (Mj j) = a
  generalize pwR ratR ε (Mj j) = c
  generalize An L g σ (t1 b) m = x
  lib_ring

end

end InPlane

#print axioms InPlane.le_two
#print axioms InPlane.scale
#print axioms InPlane.dt_nn
#print axioms InPlane.tp_tr
#print axioms InPlane.tp_eps
