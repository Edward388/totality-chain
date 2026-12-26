/-
  ym/TimeBox — T45, CL1-b3 (Band0, route 3, step 2): every box is closed in the time direction when the time side is long enough.
  A(T) is the partition function of the box with the space sides L and T time steps, for any coupling g ≥ 0 and any signs σ in [−1, 1].
    ac_ab    the action of one step is bounded by a constant of the box
    ee_two   the truncated exponentials of even order have positive lower and upper bounds on a bounded interval, for all large orders
    ker_bd   so the step kernel, divided by a factorial, lies between two positive constants at every pair of slices
    tr_gap   (1 − 2 θ^(T)) A(T)² ≤ A(2T) at the level of the traces, T = 2n + 2
    time_gap **for every δ > 0 and all large T,  (1 − δ) A(T)² ≤ A(2T)**
    time_cl  **A(T)² ≤ 1.017 A(2T) for all large T**
  No condition on the coupling, no hypothesis of a closed box.  The rate θ is 1 minus an exponentially small number in the volume of the
  slice, so the length T found here is exponentially large in that volume; it says nothing uniform in the box.
  The inequalities are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.TimeGap
import ym.InPlane
import ym.SlabLoss
import ym.UpperRat
import ym.MKDecFlow
import ym.StepIns

namespace TimeBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos SlabInt SliceKer LatKer BoxKer StepAct TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open YMChain (Pos)
open TwistBox (St pls)
open RadMom (ab ab_add ab_nn)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open UnitAct (lq lq_un)
open BoxDbl (Vm An ta' ta_cl an_bd vsy pr_pos cf_pos le_tr' cl_const)
open ClosedStep (cm sq Nb le_cg cm_le)
open PairBox (t1 t2)
open InPlane (pr_two)
open TwoUp (ee sp ev_nn)
open RpLim (TT)
open WedgeLoss (hf hf2)
open TimeGap (hf_nn Gs)
open GramCorr (Gp Zz)
open ClosedCyc (l le_dec)

/-! ## numbers -/

theorem hf_pos : Pos ratR ratO hf := ⟨hf_nn, fun e => by
  have a := hf2
  rw [e] at a
  exact HaarGenS.one_ne (a.symm.trans (show ratR.add ratR.zero ratR.zero = ratR.zero by lib_ring))⟩

theorem m1 (a b : Q) (b0 : ratO.le ratR.zero b) (a1 : ratO.le a ratR.one) (b1 : ratO.le b ratR.one) : ratO.le (ratR.mul a b) ratR.one :=
  ratO.le_trans _ _ _ (GramCorr.mr _ _ _ a1 b0) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul b)) b1)

theorem pw1 (θ : Q) (t0 : ratO.le ratR.zero θ) (t1 : ratO.le θ ratR.one) : ∀ n, ratO.le (pwR ratR θ n) ratR.one
  | 0 => ratO.le_refl _
  | n + 1 => m1 _ _ t0 (pw1 θ t0 t1 n) t1

theorem lowk (h a c T D : Q) (e : ratR.add h h = ratR.one) (a0 : ratO.le ratR.zero a) (b : ratO.le c D) (s : ratO.le ratR.one (ratR.add (ratR.mul a c) T)) (t : ratO.le T (ratR.add ratR.zero h)) :
    ratO.le h (ratR.mul a D) := by
  rw [← e] at s
  exact UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ s) (UVRec.to_sub ratR ratO _ _ t)) (ratO.mul_nonneg _ _ a0 (UVRec.to_sub ratR ratO _ _ b))) (by lib_ring)

/-- **two positive bounds of the truncated exponentials** -/
theorem ee_two (B : Q) (hB : ratO.le ratR.zero B) : ∃ lo D ρ : Q, Pos ratR ratO ρ ∧ ratO.le ρ ratR.one ∧ ratO.le ratR.zero lo ∧ ratR.mul ρ (ratR.mul D D) = ratR.mul lo lo ∧
    ∃ m0, ∀ i y, ab ratR ratO y B → ratO.le lo (ee (od (m0 + i)) y) ∧ ratO.le (ee (od (m0 + i)) y) D := by
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif B hB
  have E0 := ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N1 _ hB
  have D1 : ratO.le ratR.one (ratR.add (ExpProdE.expR ratR cfQ N1 B) (ratR.add ratR.one ratR.one)) :=
    UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ E0 one_nn) (by
      generalize ExpProdE.expR ratR cfQ N1 B = x
      lib_ring)
  generalize ratR.add (ExpProdE.expR ratR cfQ N1 B) (ratR.add ratR.one ratR.one) = D at h1 D1
  have Dp : Pos ratR ratO D := ⟨ratO.le_trans _ _ _ one_nn D1, fun e => HaarGenS.one_ne (ratO.le_antisymm _ _ (by
    rw [e] at D1
    exact D1) one_nn)⟩
  obtain ⟨v, ip, ie⟩ : ∃ v : Q, Pos ratR ratO v ∧ ratR.mul D v = ratR.one := ⟨invQ D, SphPos.inv_pos D Dp, mul_invQ D Dp.2⟩
  have v1 : ratO.le v ratR.one := UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ip.1 (UVRec.to_sub ratR ratO _ _ D1)) (by
    rw [show ratR.mul v (ratR.add D (ratR.neg ratR.one)) = ratR.add (ratR.mul D v) (ratR.neg v) by lib_ring, ie])
  have h1' : ratO.le hf ratR.one := le_dec (.l 5000) .o (by decide +kernel)
  have lp : Pos ratR ratO (ratR.mul hf v) := HomPos.pos_mul _ _ hf_pos ip
  have l1 := m1 hf v ip.1 h1' v1
  refine ⟨ratR.mul hf v, D, ratR.mul (ratR.mul (ratR.mul hf v) (ratR.mul hf v)) (ratR.mul v v), HomPos.pos_mul _ _ (HomPos.pos_mul _ _ lp lp) (HomPos.pos_mul _ _ ip ip),
    m1 _ _ (ratO.mul_nonneg _ _ ip.1 ip.1) (m1 _ _ lp.1 l1 l1) (m1 _ _ ip.1 v1 v1), lp.1, ?_, ?_⟩
  · generalize ratR.mul hf v = w
    rw [show ratR.mul (ratR.mul (ratR.mul w w) (ratR.mul v v)) (ratR.mul D D) = ratR.mul (ratR.mul w w) (ratR.mul (ratR.mul D v) (ratR.mul D v)) by lib_ring, ie]
    lib_ring
  · obtain ⟨m0, hm⟩ := SlabLoss.tt_ev B hB hf hf_pos
    refine ⟨m0, fun i y hy => ⟨?_, ratO.le_trans _ _ _ (ab_exp (od (m0 + i)) _ _ hy).1 (h1 _)⟩⟩
    have a0 := ev_nn y (m0 + i)
    have s := (sp B y (ratR.neg y) hy (ab_neg _ _ hy) (od (m0 + i))).2
    rw [show ratR.add y (ratR.neg y) = ratR.zero by lib_ring, RatUp.ee_zero] at s
    have b := ratO.le_trans _ _ _ (ab_exp (od (m0 + i)) _ _ (ab_neg _ _ hy)).1 (h1 _)
    change ratO.le (ee (od (m0 + i)) (ratR.neg y)) D at b
    have t := hm i
    change ratO.le (TT B (od (m0 + i))) (ratR.add ratR.zero hf) at t
    change ratO.le ratR.zero (ee (od (m0 + i)) y) at a0
    generalize ee (od (m0 + i)) y = a at a0 s ⊢
    generalize ee (od (m0 + i)) (ratR.neg y) = c at s b
    generalize TT B (od (m0 + i)) = T at s t
    -- h ≤ a D
    have k : ratO.le hf (ratR.mul a D) := lowk hf a c T D hf2 a0 b s t
    have k2 := GramCorr.mr _ _ _ k ip.1
    refine ratO.le_trans _ _ _ k2 (R2aAbs.leq ratR ratO _ _ ?_)
    rw [show ratR.mul (ratR.mul a D) v = ratR.mul a (ratR.mul D v) by lib_ring, ie]
    lib_ring

/-! ## the step kernel -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

def c1 (g : Q) : Q := ratR.mul (ratR.mul g ratR.one) ratR.one
def c2 (g : Q) : Q := ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) ratR.one
/-- the bound of the action of one step -/
def aB : Q := ratR.add (ss (fun _ => c1 g) (Ps L σ)) (ratR.add (ss (fun _ => c1 g) (Ps L σ)) (ss (fun _ => c2 g) (Ts L)))

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)
include hg hσ

set_option maxHeartbeats 1000000 in
theorem ac_ab (t x y : Cf) (ut : UC t) (ux : UC x) (uy : UC y) :
    ab ratR ratO (ratR.add (ss (tm g (lq x)) (Ps L σ)) (ratR.add (ss (tm g (lq y)) (Ps L σ)) (ss (ta g t x y) (Ts L)))) (aB L g σ) := by
  have p : ∀ z : Cf, UC z → ab ratR ratO (ss (tm g (lq z)) (Ps L σ)) (ss (fun _ => c1 g) (Ps L σ)) := fun z uz => ab_ss _ _ _ (fun e he => by
    obtain ⟨w, p, _, _, e1⟩ := ps_mem L σ e he
    have s : ab ratR ratO e.1 ratR.one := by
      rw [e1]
      exact hσ w p
    exact ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self g hg) s) (re4_ab _ _ _ _ (UnitAct.lq_un z _ uz) (UnitAct.lq_un z _ uz) (UnitAct.lq_un z _ uz) (UnitAct.lq_un z _ uz)))
  exact ab_add ratR ratO _ _ _ _ (p x ux) (ab_add ratR ratO _ _ _ _ (p y uy) (ab_ss _ _ _ (fun τ _ =>
    ab_mul2 _ _ _ _ (ab_self _ (ratO.mul_nonneg _ _ hg LimLe.two_pos.1)) (re4_ab _ _ _ _ (UnitAct.lq_un x _ ux) (UnitAct.lq_un t _ ut) (UnitAct.lq_un y _ uy) (UnitAct.lq_un t _ ut)))))

omit hσ in
theorem ab_nn0 : ratO.le ratR.zero (aB L g σ) := by
  have a1 : ratO.le ratR.zero (c1 g) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hg one_nn) one_nn
  have a2 : ratO.le ratR.zero (c2 g) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hg LimLe.two_pos.1) one_nn
  exact LimLe.add_nn _ _ (StartSmall.ss_nn _ (fun _ => a1) _) (LimLe.add_nn _ _ (StartSmall.ss_nn _ (fun _ => a1) _) (StartSmall.ss_nn _ (fun _ => a2) _))

/-- the factorial -/
abbrev fq (m : Nat) : Q := qN (factN (od m))

omit hg hσ in
theorem fq_nn (m : Nat) : ratO.le ratR.zero (fq m) := by
  unfold fq
  rw [← HaarPos.cN_q]
  exact B2Box.cN_nn ratR ratO one_nn _

set_option maxHeartbeats 1000000 in
/-- **the step kernel between two constants** -/
theorem ker_bd (m : Nat) (lo D : Q) (h : ∀ y, ab ratR ratO y (aB L g σ) → ratO.le lo (ee (od m) y) ∧ ratO.le (ee (od m) y) D)
    (x y : Cf) (hx : x.length = Sl L) (hy : y.length = Sl L) (ux : UC x) (uy : UC y) :
    ratO.le (ratR.mul (fq m) lo) (evC SU2.N (Vm L g σ m) (cat [x, y])) ∧ ratO.le (evC SU2.N (Vm L g σ m) (cat [x, y])) (ratR.mul (fq m) D) := by
  have v : ∀ t : Cf, t.length = L.1 * L.2.1 * L.2.2 → UC t →
      ratO.le (ratR.mul (fq m) lo) (evC SU2.N (fz (L.1 * L.2.1 * L.2.2) (x ++ y) (Fk (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od m) g (Ps L σ) (Ts L))) t) ∧
      ratO.le (evC SU2.N (fz (L.1 * L.2.1 * L.2.2) (x ++ y) (Fk (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od m) g (Ps L σ) (Ts L))) t) (ratR.mul (fq m) D) := fun t ht ut => by
    have a := h _ (ac_ab L g σ hg hσ t x y ut ux uy)
    rw [fz_val _ _ t _ ht, act_val _ _ (od m) g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) t x y ht hx hy ut ux uy, ExpGain.E_ex]
    exact ⟨LimLe.le_mulr _ _ _ (fq_nn m) a.1, LimLe.le_mulr _ _ _ (fq_nn m) a.2⟩
  have e : evC SU2.N (Vm L g σ m) (cat [x, y]) = integN SU2 haarSU2 (L.1 * L.2.1 * L.2.2) (fz (L.1 * L.2.1 * L.2.2) (x ++ y) (Fk (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od m) g (Ps L σ) (Ts L))) := by
    show evC SU2.N (iL (L.1 * L.2.1 * L.2.2) _) (x ++ (y ++ [])) = _
    rw [apnil, iL_fz]
    rfl
  have ic := fun k => OneLink.int_const SU2 haarSU2 HaarOKSU2.haar_ok (L.1 * L.2.1 * L.2.2) k
  rw [e]
  constructor
  · rw [← ic (ratR.mul (fq m) lo)]
    refine int_mono _ _ _ (fun t ht ut => ?_)
    have q : evC SU2.N (mpC (ratR.mul (fq m) lo)) t = ratR.mul (fq m) lo := evP_C _ _
    rw [q]
    exact (v t ht ut).1
  · rw [← ic (ratR.mul (fq m) D)]
    refine int_mono _ _ _ (fun t ht ut => ?_)
    have q : evC SU2.N (mpC (ratR.mul (fq m) D)) t = ratR.mul (fq m) D := evP_C _ _
    rw [q]
    exact (v t ht ut).2

omit hg hσ in
/-- the arithmetic of the gap -/
theorem gar (t z w : Q) (t0 : ratO.le ratR.zero t) (g0 : ratO.le ratR.zero (ratR.add z (ratR.neg w))) (h : ratO.le (ratR.add z (ratR.neg w)) (ratR.mul t (ratR.add z w))) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add t t))) z) w :=
  UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ t0 g0)) (by lib_ring)

/-- **the gap at the level of the traces** -/
theorem tr_gap : ∃ θ : Q, ratO.le ratR.zero θ ∧ ratO.le θ ratR.one ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg θ)) ∧ ∃ m0, ∀ i n,
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add (pwR ratR θ (t1 n + 1)) (pwR ratR θ (t1 n + 1))))) (ratR.mul (ta' L g σ (t1 n) (m0 + i)) (ta' L g σ (t1 n) (m0 + i))))
      (ta' L g σ (t2 n) (m0 + i)) := by
  obtain ⟨lo, D, ρ, rp, r1, l0, re, m0, hm⟩ := ee_two (aB L g σ) (ab_nn0 L g σ hg)
  have o : ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg ρ))) = ρ := by lib_ring
  have T0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg ρ)) := UVRec.to_sub ratR ratO _ _ r1
  have T1 : ratO.le (ratR.add ratR.one (ratR.neg ρ)) ratR.one := UVRec.of_cert ratR ratO _ _ _ rp.1 (by lib_ring)
  refine ⟨ratR.add ratR.one (ratR.neg ρ), T0, T1, by rw [o]; exact rp, m0, fun i n => ?_⟩
  have q := TimeGap.gap_pt (Sl L) (Vm L g σ (m0 + i)) (vsy L g σ _) (ratR.mul (fq (m0 + i)) lo) (ratR.mul (fq (m0 + i)) D) _ (ratO.mul_nonneg _ _ (fq_nn _) l0) T0 T1 (by
    rw [o]
    refine R2aAbs.leq ratR ratO _ _ ?_
    generalize fq (m0 + i) = f
    rw [show ratR.mul ρ (ratR.mul (ratR.mul f D) (ratR.mul f D)) = ratR.mul (ratR.mul f f) (ratR.mul ρ (ratR.mul D D)) by lib_ring, re]
    lib_ring) (ker_bd L g σ hg hσ (m0 + i) lo D (hm i)) (t1 n)
  have g0 := GramCorr.gp_nn (Sl L) _ (GramCorr.gr_kp (Sl L) _ (vsy L g σ (m0 + i)) n)
  have z := GramCorr.zz_tr (Sl L) _ (vsy L g σ (m0 + i)) n
  unfold Gs Gp at q
  unfold Gp at g0
  change Zz (Sl L) (kp (Sl L) (Vm L g σ (m0 + i)) (t1 n)) = tr (Sl L) (kp (Sl L) (Vm L g σ (m0 + i)) (t2 n)) at z
  change ratO.le ratR.zero (ratR.add _ (ratR.neg (Zz (Sl L) (kp (Sl L) (Vm L g σ (m0 + i)) (t1 n))))) at g0
  rw [z] at q g0
  have a := gar _ _ _ (TwistGrow.pw_nn _ T0 _) g0 q
  have s := LimLe.le_mulr _ _ _ (SphPos.sq0 (pr (fun _ => cfQ (od (m0 + i))) (t1 n + 1))) a
  unfold ta'
  rw [pr_two _ (t1 n)]
  generalize pwR ratR (ratR.add ratR.one (ratR.neg ρ)) (t1 n + 1) = t at s ⊢
  change ratO.le _ (ratR.mul _ (tr (Sl L) (kp (Sl L) (Vm L g σ (m0 + i)) (t2 n))))
  generalize pr (fun _ => cfQ (od (m0 + i))) (t1 n + 1) = p at s ⊢
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ (m0 + i)) (t2 n)) = w at s ⊢
  change ratO.le _ _ at s
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ (m0 + i)) (t1 n)) = x at s ⊢
  exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) s

/-- **the loss tends to 1 in the time direction, at every coupling and over every space box** -/
theorem time_gap (δ : Q) (hδ : Pos ratR ratO δ) : ∃ n0, ∀ n, Le (cm (ratR.add ratR.one (ratR.neg δ)) (sq (An L g σ (t1 (n0 + n))))) (An L g σ (t2 (n0 + n))) := by
  obtain ⟨θ, T0, T1, Tp, m0, h⟩ := tr_gap L g σ hg hσ
  obtain ⟨n0, hn⟩ := MKDecFlow.pw_small ratR ratO one_nn UpperRat.harchQ θ (ratR.mul δ hf) T0 Tp (HomPos.pos_mul _ _ hδ hf_pos)
  refine ⟨n0, fun n => ?_⟩
  refine le_tr' (fun m => ratR.mul (ratR.add ratR.one (ratR.neg δ)) (ratR.mul (ta' L g σ (t1 (n0 + n)) m) (ta' L g σ (t1 (n0 + n)) m))) (ta' L g σ (t2 (n0 + n))) _ _ ⟨m0, fun i => ?_⟩
    (cl_const _ _ _ (mul_cl _ _ _ _ (ta_cl L g σ hg hσ _) (ta_cl L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _)) (LimLe.bd_mul _ _ (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _))) (ta_cl L g σ hg hσ _)
  refine ratO.le_trans _ _ _ (GramCorr.mr _ _ _ ?_ (SphPos.sq0 _)) (h i (n0 + n))
  have e : t1 (n0 + n) + 1 = n0 + (n0 + n + n + 2) := by
    show n0 + n + (n0 + n) + 1 + 1 = _
    lib_nat
  have k : ratO.le (pwR ratR θ (t1 (n0 + n) + 1)) (ratR.mul δ hf) := by
    rw [e, FamLim.pw_addQ]
    refine ratO.le_trans _ _ _ ?_ hn
    refine ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (TwistGrow.pw_nn _ T0 _) (pw1 θ T0 T1 _)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  generalize pwR ratR θ (t1 (n0 + n) + 1) = t at k ⊢
  have w := UVRec.to_sub ratR ratO _ _ (ratO.add_le_add _ _ _ _ k k)
  refine UVRec.of_cert ratR ratO _ _ _ w ?_
  rw [← ratR.mul_comm hf, show ratR.add (ratR.mul hf δ) (ratR.mul hf δ) = ratR.mul (ratR.add hf hf) δ by
    generalize hf = h
    lib_ring, hf2]
  lib_ring

omit hg hσ in
/-- 1/64 -/
theorem d64 : ∃ δ : Q, Pos ratR ratO δ ∧ ratO.le (ratR.add ratR.one (ratR.mul (l 10170) δ)) (l 10170) := by
  have p2 := HomPos.pos_mul _ _ hf_pos hf_pos
  exact ⟨ratR.mul (ratR.mul hf hf) (ratR.mul (ratR.mul hf hf) (ratR.mul hf hf)), HomPos.pos_mul _ _ p2 (HomPos.pos_mul _ _ p2 p2),
    le_dec (.add .o (.mul (.l 10170) (.mul (.mul (.l 5000) (.l 5000)) (.mul (.mul (.l 5000) (.l 5000)) (.mul (.l 5000) (.l 5000)))))) (.l 10170) (by decide +kernel)⟩

omit hg hσ in
theorem fin (a b z : Q) (q : ratO.le (ratR.add ratR.one (ratR.mul a b)) a) (s : ratO.le ratR.zero z) : ratO.le z (ratR.mul a (ratR.mul (ratR.add ratR.one (ratR.neg b)) z)) :=
  UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ q) s) (by lib_ring)

/-- **every box is closed in the time direction for all large times** -/
theorem time_cl : ∃ n0, ∀ n, Le (sq (An L g σ (t1 (n0 + n)))) (cm (l 10170) (An L g σ (t2 (n0 + n)))) := by
  obtain ⟨δ, p, q⟩ := d64
  obtain ⟨n0, h⟩ := time_gap L g σ hg hσ δ p
  refine ⟨n0, fun n => ?_⟩
  exact le_tran _ _ _ (le_of _ _ (fun m => fin (l 10170) δ _ q (SphPos.sq0 (An L g σ (t1 (n0 + n)) m)))) (cm_le (l 10170) (le_dec .z (.l 10170) (by decide +kernel)) _ _ (h n))

end

end TimeBox

#print axioms TimeBox.ee_two
#print axioms TimeBox.ac_ab
#print axioms TimeBox.ker_bd
#print axioms TimeBox.tr_gap
#print axioms TimeBox.time_gap
#print axioms TimeBox.time_cl
