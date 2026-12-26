/-
  ym/TwoUp — T45, CL1-b2, step 4c: the partition function of the doubly twisted box grows at most like e^{t (P − 2/3)} in β,
  P the number of plaquettes.  Without the twist the exponent would be P; the loss 2/3 is the minimal action of ym/BoxFlux.
    sp          |e_N(a) e_N(c) − e_N(a + c)| ≤ T_N(b) for |a|, |c| ≤ b
    ev_nn       e_N(c) ≥ 0 for every c, N even
    cmp         e_N((t+β) S) ≤ (e_N(t M) + T_N) e_N(β S) + T_N for S ≤ M, N even
    two_up      **Z(β + t) ≤ (e_N(t (P − 2/3)) + T_N) Z(β) + T_N** for the doubly twisted box, β, t ≥ 0, N even
  T_N = TT ((t+β) 2P) N of ym/RpLim tends to 0 (RpLim.err_small).  Lean 4 core only, no axioms.
-/
import ym.UnitAct
import ym.EvenLow

namespace TwoUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct
open SphPos hiding nP
open RadMom (ab)
open LinkGauge (plqS)
open PlaqW TwistGap TwistBox RpPlaq RpTwist BoxFlux RpLim

/-- the truncated exponential -/
def ee (N : Nat) (x : Q) : Q := ExpProdE.expR ratR ExpRat.cfQ N x

/-! ## scalar facts -/

theorem bdC (b c : Q) (h1 : ratO.le ratR.zero (ratR.add b (ratR.neg c))) (h2 : ratO.le ratR.zero (ratR.add b c)) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0) b (mpC c) := by
  constructor
  · refine (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).cert_ext _ _ (fun y => ?_) ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).cert_const _ h1)
    have a1 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_const (ratR.add b (ratR.neg c)) y
    have a2 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_add ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).const b)
      ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).neg ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).const c)) y
    have a3 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_neg ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).const c) y
    have a4 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_const b y
    have a5 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_const c y
    exact a1.trans ((a2.trans (by rw [a3, a4, a5])).symm)
  · refine (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).cert_ext _ _ (fun y => ?_) ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).cert_const _ h2)
    have a1 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_const (ratR.add b c) y
    have a2 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_add ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).const b)
      ((HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).const c) y
    have a4 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_const b y
    have a5 := (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0).ev_const c y
    exact a1.trans ((a2.trans (by rw [a4, a5])).symm)

theorem ab_bd (b c : Q) (h : ab ratR ratO c b) : BoundE.Bd ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0) b (mpC c) :=
  bdC b c (UVRec.to_sub ratR ratO _ _ h.1) (ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ h.2) (R2aAbs.leq ratR ratO _ _ (by lib_ring)))

theorem ev_EpC (c : Q) (N : Nat) (ρ : Nat → Q) : evP ρ (Ep (mpC c) N) = ee N c := by
  rw [ev_Ep, evP_C]
  rfl

/-- **e_N(a) e_N(c) against e_N(a + c)** -/
theorem sp (b a c : Q) (ha : ab ratR ratO a b) (hc : ab ratR ratO c b) (N : Nat) :
    ratO.le (ratR.mul (ee N a) (ee N c)) (ratR.add (ee N (ratR.add a c)) (TT b N)) ∧
      ratO.le (ee N (ratR.add a c)) (ratR.add (ratR.mul (ee N a) (ee N c)) (TT b N)) := by
  have k := close SU2 haarSU2 HaarOKSU2.haar_ok 0 b (mpC a) (mpC c) (ab_bd b a ha) (ab_bd b c hc) N
  rw [HaarGenP.integN_zero, HaarGenP.integN_zero, evP_mul, ev_EpC, ev_EpC, ev_Ep, evP_add, evP_C, evP_C] at k
  change ratO.le _ (ratR.add (ratR.mul (ee N a) (ee N c)) (ratR.neg (ee N (ratR.add a c)))) ∧ ratO.le (ratR.add (ratR.mul (ee N a) (ee N c)) (ratR.neg (ee N (ratR.add a c)))) _ at k
  generalize ratR.mul (ee N a) (ee N c) = x at k ⊢
  generalize ee N (ratR.add a c) = y at k ⊢
  generalize TT b N = T at k ⊢
  exact ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ k.2) (by lib_ring), UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ k.1) (by lib_ring)⟩

/-- **the truncated exponential of even order is nonnegative everywhere** -/
theorem ev_nn (c : Q) (m : Nat) : ratO.le ratR.zero (ee (2 * m + 2) c) := by
  have p := (EvenLow.I_low ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0) one_nn HaarGenS.one_ne (mpC c) m).2.1
  have e := (HaarGenP.integN_zero SU2 haarSU2 (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0) (mpC c) (2 * m + 2))).trans
    ((LinkSign.ev_EHg SU2 haarSU2 HaarOKSU2.haar_ok 0 (fun _ => oneQ) (mpC c) (2 * m + 2)).trans
      ((congrArg (fun x => PolyJensen.E ratR x (2 * m + 2)) (evP_C (fun _ => oneQ) c)).trans (ExpGain.E_ex c (2 * m + 2))))
  exact B2Box.nn_cancel ratR ratO _ _ (ActLim.fact_cN_pos _) (ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ e))

theorem ee_one (N : Nat) (d : Q) (hd : ratO.le ratR.zero d) : ratO.le ratR.one (ee N d) := by
  have m := ZNGBound.expR_mono d hd 0 N
  rw [Nat.zero_add] at m
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) m
  show ratR.one = ratR.add ratR.zero (ratR.mul ratR.one ratR.one)
  lib_ring

/-- **the scalar comparison** -/
theorem cmp (b t β S M : Q) (ht : ratO.le ratR.zero t) (hS : ratO.le S M) (h1 : ab ratR ratO (ratR.mul t S) b)
    (h2 : ab ratR ratO (ratR.mul t (ratR.add M (ratR.neg S))) b) (h3 : ab ratR ratO (ratR.mul β S) b) (m : Nat) :
    ratO.le (ee (2 * m + 2) (ratR.mul (ratR.add t β) S))
      (ratR.add (ratR.mul (ratR.add (ee (2 * m + 2) (ratR.mul t M)) (TT b (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β S))) (TT b (2 * m + 2))) := by
  have p1 := (sp b _ _ h1 h3 (2 * m + 2)).2
  have p2 := (sp b _ _ h1 h2 (2 * m + 2)).1
  rw [show ratR.add (ratR.mul t S) (ratR.mul β S) = ratR.mul (ratR.add t β) S from by lib_ring] at p1
  rw [show ratR.add (ratR.mul t S) (ratR.mul t (ratR.add M (ratR.neg S))) = ratR.mul t M from by lib_ring] at p2
  have d1 := UVRec.to_sub ratR ratO _ _ (ee_one (2 * m + 2) _ (ratO.mul_nonneg _ _ ht (UVRec.to_sub ratR ratO _ _ hS)))
  have n1 := ev_nn (ratR.mul t S) m
  have n3 := ev_nn (ratR.mul β S) m
  generalize ee (2 * m + 2) (ratR.mul t (ratR.add M (ratR.neg S))) = D at *
  generalize ee (2 * m + 2) (ratR.mul t S) = A at *
  generalize ee (2 * m + 2) (ratR.mul β S) = B at *
  generalize ee (2 * m + 2) (ratR.mul t M) = E at *
  generalize ee (2 * m + 2) (ratR.mul (ratR.add t β) S) = F at *
  generalize TT b (2 * m + 2) = T at *
  have q := UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ p2) (ratO.mul_nonneg _ _ n1 d1)
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ p1) (ratO.mul_nonneg _ _ n3 q)) (by lib_ring)

/-! ## the box -/

/-- the number of plaquettes minus 2/3 -/
def mS (k : Nat) : Q := ratR.add (nP k) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (invQ (SU2Char.cN ratR 3))))

theorem mS_thr (k : Nat) : ratR.add (thr ratR (mS k)) (ratR.add ratR.one ratR.one) = thr ratR (nP k) := by
  have i : ratR.mul (SU2Char.cN ratR 3) (invQ (SU2Char.cN ratR 3)) = ratR.one := mul_invQ _ (ActLog.cN_pos 3 (Nat.succ_pos 2)).2
  have i' : ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) (invQ (SU2Char.cN ratR 3)) = ratR.one := i
  unfold mS thr
  generalize invQ (SU2Char.cN ratR 3) = y at i' ⊢
  generalize nP k = P
  refine Eq.trans (b := ratR.add (ratR.add (ratR.add (ratR.add P P) P) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one)
    (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) y)))) (ratR.add ratR.one ratR.one)) (by lib_ring) ?_
  rw [i']
  lib_ring

theorem thr_le (x y : Q) (h : ratO.le (thr ratR x) (thr ratR y)) : ratO.le x y := by
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 3 (Nat.succ_pos 2))
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ h) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) _
  unfold thr
  lib_ring

/-- the signed plaquette sum at a configuration -/
def Sg (k : Nat) (c : List (Nat → Q)) : Q := SS k (fun z p => ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 c) z p))

section
variable (k : Nat) (c : List (Nat → Q)) (hl : c.length = nL k) (h : UC c)

include hl h in
theorem sg_up : ratO.le (Sg k c) (mS k) := by
  apply thr_le
  have a := sum_pt k c hl h
  rw [← mS_thr k] at a
  change ratO.le (ratR.add (thr ratR (Sg k c)) _) _ at a
  generalize thr ratR (Sg k c) = x at a ⊢
  generalize thr ratR (mS k) = y at a ⊢
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ a) (by lib_ring)

/-- the real part of a unit quaternion is at most 1 in size -/
theorem un_ab (q : H4 Q) (hq : qn ratR q = ratR.one) : ab ratR ratO q.w ratR.one := by
  apply sq_ab _ _ one_nn
  have e : ratR.mul ratR.one ratR.one = qn ratR q := by
    rw [hq]
    lib_ring
  rw [e]
  refine UVRec.of_cert ratR ratO _ _ (nr ratR q.v) (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (sq0 q.v.x) (sq0 q.v.y)) (sq0 q.v.z)) ?_
  unfold qn
  generalize nr ratR q.v = n
  lib_ring

theorem one_add (x : Q) (h : ab ratR ratO x ratR.one) : ratO.le ratR.zero (ratR.add ratR.one x) :=
  ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ h.2) (R2aAbs.leq ratR ratO _ _ (by lib_ring))

include hl h in
theorem sg_lo : ratO.le (ratR.neg (nP k)) (Sg k c) := by
  have e : Sg k c = SS k (fun z p => (PL k (fld k c) z p).w) := SS_ext k _ _ (fun z p hz hp => (pl_wv k c hl h z p hz hp).symm)
  have a : ratO.le ratR.zero (SS k (fun z p => ratR.add ratR.one (PL k (fld k c) z p).w)) := by
    unfold SS
    exact sl_nn _ (fun z => sl_nn _ (fun p => one_add _ (un_ab _ (PL_un k (fld k c) (fun _ _ => lq_un c _ h) z p))) _) _
  rw [SS_add k (fun _ _ => ratR.one) (fun z p => (PL k (fld k c) z p).w), ← e] at a
  change ratO.le _ (ratR.add (nP k) (Sg k c)) at a
  exact UVRec.of_cert ratR ratO _ _ _ a (by lib_ring)

end

theorem nP_nn (k : Nat) : ratO.le ratR.zero (nP k) := by
  unfold nP SS
  exact sl_nn _ (fun _ => sl_nn _ (fun _ => one_nn) _) _

theorem mS_le (k : Nat) : ratO.le (mS k) (nP k) :=
  UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ one_nn one_nn) (inv_pos _ (ActLog.cN_pos 3 (Nat.succ_pos 2))).1) (by
    unfold mS
    generalize invQ (SU2Char.cN ratR 3) = y
    generalize nP k = P
    lib_ring)

/-- the size used for the truncation error -/
def bT (k : Nat) (t β : Q) : Q := ratR.mul (ratR.add t β) (ratR.add (nP k) (nP k))

/-- **the comparison at one configuration** -/
theorem cmp_pt (k : Nat) (c : List (Nat → Q)) (hl : c.length = nL k) (h : UC c) (t β : Q) (ht : ratO.le ratR.zero t) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (ee (2 * m + 2) (ratR.mul (ratR.add t β) (Sg k c)))
      (ratR.add (ratR.mul (ratR.add (ee (2 * m + 2) (ratR.mul t (mS k))) (TT (bT k t β) (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (Sg k c)))) (TT (bT k t β) (2 * m + 2))) := by
  have u := sg_up k c hl h
  have l := UVRec.to_sub ratR ratO _ _ (sg_lo k c hl h)
  have v := UVRec.to_sub ratR ratO _ _ (mS_le k)
  have P0 := nP_nn k
  have u' := UVRec.to_sub ratR ratO _ _ u
  have g := UVRec.nn_add ratR ratO _ _ u' v
  have tP := ratO.mul_nonneg _ _ ht P0
  have bP := ratO.mul_nonneg _ _ hβ P0
  have tl := ratO.mul_nonneg _ _ ht l
  have bl := ratO.mul_nonneg _ _ hβ l
  have tg := ratO.mul_nonneg _ _ ht g
  have bg := ratO.mul_nonneg _ _ hβ g
  have tv := ratO.mul_nonneg _ _ ht v
  have tu := ratO.mul_nonneg _ _ ht u'
  have bb := UVRec.nn_add ratR ratO _ _ bP bP
  refine cmp (bT k t β) t β (Sg k c) (mS k) ht u ?_ ?_ ?_ m <;> unfold bT <;>
    generalize Sg k c = S at * <;> generalize mS k = M at * <;> generalize nP k = P at *
  · exact ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ tg (UVRec.nn_add ratR ratO _ _ tP bb)) (by lib_ring),
      UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ tl (UVRec.nn_add ratR ratO _ _ tP bb)) (by lib_ring)⟩
  · exact ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ tv (UVRec.nn_add ratR ratO _ _ tl bb)) (by lib_ring),
      UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ tu (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ tP tP) bb)) (by lib_ring)⟩
  · exact ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ bg (UVRec.nn_add ratR ratO _ _ bP (UVRec.nn_add ratR ratO _ _ tP tP))) (by lib_ring),
      UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ bl (UVRec.nn_add ratR ratO _ _ bP (UVRec.nn_add ratR ratO _ _ tP tP))) (by lib_ring)⟩

theorem ev_wt (k : Nat) (β : Q) (N : Nat) (c : List (Nat → Q)) : evC SU2.N (Ep (YL SU2.N β (plqS (sg FF) k)) N) c = ee N (ratR.mul β (Sg k c)) := by
  show evP (valOf 8 c) (Ep (YL SU2.N β (plqS (sg FF) k)) N) = _
  rw [ev_Ep, ev_YS]
  rfl

/-- **the doubly twisted partition function grows at most like e^{t (P − 2/3)}** -/
theorem two_up (k : Nat) (t β : Q) (ht : ratO.le ratR.zero t) (hβ : ratO.le ratR.zero β) (m : Nat) :
    ratO.le (zt SU2 haarSU2 (sg FF) k (ratR.add t β) (2 * m + 2))
      (ratR.add (ratR.mul (ratR.add (ee (2 * m + 2) (ratR.mul t (mS k))) (TT (bT k t β) (2 * m + 2))) (zt SU2 haarSU2 (sg FF) k β (2 * m + 2)))
        (TT (bT k t β) (2 * m + 2))) := by
  have a := int_mono (nL k) (Ep (YL SU2.N (ratR.add t β) (plqS (sg FF) k)) (2 * m + 2))
    (mpAdd (mpScale (ratR.add (ee (2 * m + 2) (ratR.mul t (mS k))) (TT (bT k t β) (2 * m + 2))) [] (Ep (YL SU2.N β (plqS (sg FF) k)) (2 * m + 2)))
      (mpScale (TT (bT k t β) (2 * m + 2)) [] (mpC oneQ))) (fun c hc hu => by
    rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2, ev_wt, ev_wt, show evC SU2.N (mpC oneQ) c = ratR.one from evP_C _ _]
    refine ratO.le_trans _ _ _ (cmp_pt k c hc hu t β ht hβ m) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize TT (bT k t β) (2 * m + 2) = T
    generalize ee (2 * m + 2) (ratR.mul t (mS k)) = E
    lib_ring)
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale, HaarGenE.integN_one SU2 haarSU2 HaarOKSU2.haar_ok] at a
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.add (ratR.mul _ (zt SU2 haarSU2 (sg FF) k β (2 * m + 2))) (ratR.mul (TT (bT k t β) (2 * m + 2)) ratR.one) = _
  generalize TT (bT k t β) (2 * m + 2) = T
  generalize ee (2 * m + 2) (ratR.mul t (mS k)) = E
  generalize zt SU2 haarSU2 (sg FF) k β (2 * m + 2) = z
  lib_ring

end TwoUp

#print axioms TwoUp.sp
#print axioms TwoUp.ev_nn
#print axioms TwoUp.cmp
#print axioms TwoUp.cmp_pt
#print axioms TwoUp.two_up
