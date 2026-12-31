/-
  ym/EnBase — T45, CL1-b3 (Band0, region of BandP, step 47m-12h): the energy of a step does not depend on the base.
  In ym/PtVec a point is written over a base X, its links are X_l u_l.  Every cell of ym/OneWay has its own base, but there is one kernel for all cells.
    Cp       the points of the finite sums: m time links and nl links of the slice
    E0       the energy of a step between two such points: twice (M - the sum over the plaquettes), and the weight of the tree links
    pt       a point over the base B
    en_eq    **the energy of ym/PtVec over the base B is E0, for every base B whose tree links are 1**
    ot un xt the points are 1 outside the range, unitary, and determined by their values
    tr sh    the shift of a point by a family of unit quaternions
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ExchNum

namespace EnBase

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss
open SliceGp (Un Cf vl unG un_ext)
open StepForm (Ix cfg tq px py Ts Mc)
open StepRev (bs)
open FlatStep (pl mv)
open ShiftNear (im)
open PtVec (Pt Ot En Ee Tw shf)
open StpBox (Pe)

/-- the points: the time links and the links of the slice -/
def Cp (nl m : Nat) : Type := Cf ratR m × Cf ratR nl

variable (nl m : Nat) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

/-- **the energy of a step** -/
def E0 (x y : Cp nl m) : Q :=
  ratR.add (ratR.add (ratR.add (Mc ratR a b L P) (ratR.neg (Ts ratR a b s t L P (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))))))
    (ratR.add (Mc ratR a b L P) (ratR.neg (Ts ratR a b s t L P (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2)))))))
    (ratR.mul n (ratR.add (sm ratR (fun i => qn ratR (im ratR (vl ratR nl x.2 i))) Tr) (sm ratR (fun i => qn ratR (im ratR (vl ratR nl y.2 i))) Tr)))

/-- the point over the base B -/
def pt (B : Cf ratR nl) (x : Cp nl m) : Pt Q := ⟨vl ratR m x.1, fun i => qm ratR (qc ratR (vl ratR nl B i)) (vl ratR nl x.2 i)⟩

theorem can (q z : H4 Q) (h : qn ratR q = ratR.one) : qm ratR q (qm ratR (qc ratR q) z) = z := by
  have g := GaugeAct.can' (qc ratR q) z ((RectStokes.qn_qc ratR q).trans h)
  rw [show qc ratR (qc ratR q) = q from qcc q] at g
  exact g
where
  qcc (q : H4 Q) : qc ratR (qc ratR q) = q := by
    cases q with | mk w v =>
    cases v
    apply SheetSum.h4_ext <;> (dsimp only [qc, TwistGap.ng]; try lib_ring)

theorem vl_out : ∀ (n : Nat) (x : Cf ratR n) i, n ≤ i → vl ratR n x i = qo ratR
  | 0, _, _, _ => rfl
  | n + 1, _, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, x, i + 1, h => vl_out n x.2 i (Nat.le_of_succ_le_succ h)

theorem vl_xt : ∀ (n : Nat) (x y : Cf ratR n), (∀ i, vl ratR n x i = vl ratR n y i) → x = y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    have e1 : x1 = y1 := un_ext ratR _ _ (h 0)
    have e2 : x2 = y2 := vl_xt n x2 y2 (fun i => h (i + 1))
    rw [e1, e2]

theorem oo : qm ratR (qc ratR (qo ratR)) (qo ratR) = qo ratR := by
  apply SheetSum.h4_ext <;> (dsimp only [qm, qc, qo, TwistGap.ng, TwistGap.dot, TwistGap.ad, TwistGap.sc, TwistGap.cr]; try lib_ring)

/-- 1 outside the range -/
theorem ot (B : Cf ratR nl) (x : Cp nl m) : Ot ratR nl m (pt nl m B x) :=
  ⟨fun v g => vl_out m x.1 v g, fun l g => by
    show qm ratR (qc ratR (vl ratR nl B l)) (vl ratR nl x.2 l) = _
    rw [vl_out nl B l g, vl_out nl x.2 l g]
    exact oo⟩

theorem un (B : Cf ratR nl) (x : Cp nl m) : StpBox.Un ratR (pt nl m B x) :=
  ⟨fun i => SliceGp.vl_un ratR m x.1 i, fun i => RectStokes.un_mul ratR _ _ ((RectStokes.qn_qc ratR _).trans (SliceGp.vl_un ratR nl B i)) (SliceGp.vl_un ratR nl x.2 i)⟩

theorem xt (B : Cf ratR nl) (x y : Cp nl m) (h : Pe (pt nl m B x) (pt nl m B y)) : x = y := by
  have e1 := vl_xt m x.1 y.1 h.h
  have e2 := vl_xt nl x.2 y.2 (fun i => by
    have g := congrArg (fun z => qm ratR (vl ratR nl B i) z) (h.g i)
    have u := SliceGp.vl_un ratR nl B i
    exact (can _ _ u).symm.trans (g.trans (can _ _ u)))
  cases x
  cases y
  exact congr (congrArg Prod.mk e1) e2

/-- **the energy over a base with the tree links 1** -/
theorem en_eq (B : Cf ratR nl) (hB : ∀ i, i ∈ Tr → vl ratR nl B i = qo ratR) (x y : Cp nl m) :
    En ratR (vl ratR nl B) a b n s t L P Tr (pt nl m B x) (pt nl m B y) = E0 nl m a b n s t L P Tr x y := by
  have c : ∀ i, mv ratR (bs ratR (vl ratR nl B)) (cfg (pt nl m B y).h (pt nl m B x).g (pt nl m B y).g) i = cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2) i := fun i => match i with
    | Sum.inl v => FlatStep.one_qm' ratR _
    | Sum.inr (Sum.inl l) => can _ _ (SliceGp.vl_un ratR nl B l)
    | Sum.inr (Sum.inr l) => can _ _ (SliceGp.vl_un ratR nl B l)
  have d : ∀ q, pl ratR (mv ratR (bs ratR (vl ratR nl B)) (cfg (pt nl m B y).h (pt nl m B x).g (pt nl m B y).g)) q = pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2)) q := fun q => by
    unfold FlatStep.pl
    rw [c, c, c, c]
  have e : Ts ratR a b s t L P (pl ratR (mv ratR (bs ratR (vl ratR nl B)) (cfg (pt nl m B y).h (pt nl m B x).g (pt nl m B y).g))) = Ts ratR a b s t L P (pl ratR (cfg (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2))) := by
    unfold StepForm.Ts
    rw [sm_cg ratR _ _ d, sm_cg ratR _ _ d, sm_cg ratR _ _ d]
  have o : ∀ z : H4 Q, qm ratR (qc ratR (qo ratR)) z = z := fun z => by
    have g := can (qo ratR) z (by
      dsimp only [qn, qo, TwistGap.nr, TwistGap.dot]
      lib_ring)
    rw [FlatStep.one_qm'] at g
    exact g
  have f : ∀ z : Cp nl m, sm ratR (fun i => qn ratR (im ratR ((pt nl m B z).g i))) Tr = sm ratR (fun i => qn ratR (im ratR (vl ratR nl z.2 i))) Tr := fun z =>
    StepForm.sm_mem ratR _ _ Tr (fun i hi => by
      show qn ratR (im ratR (qm ratR (qc ratR (vl ratR nl B i)) (vl ratR nl z.2 i))) = _
      rw [hB i hi, o])
  show ratR.add (ratR.add (ratR.add _ (ratR.neg (Ts ratR a b s t L P _))) (ratR.add _ (ratR.neg (Ts ratR a b s t L P _))))
    (ratR.mul n (ratR.add (sm ratR (fun i => qn ratR (im ratR ((pt nl m B x).g i))) Tr) (sm ratR (fun i => qn ratR (im ratR ((pt nl m B y).g i))) Tr))) = _
  rw [e, f x, f y]
  rfl

/-! ## shifts -/

/-- the configuration with the values f -/
def mk : (n : Nat) → (f : Nat → H4 Q) → (∀ i, qn ratR (f i) = ratR.one) → Cf ratR n
  | 0, _, _ => ()
  | n + 1, f, h => (⟨f 0, h 0⟩, mk n (fun i => f (i + 1)) (fun i => h (i + 1)))

theorem vl_mk : ∀ n f h i, i < n → vl ratR n (mk n f h) i = f i
  | 0, _, _, i, g => absurd g (Nat.not_lt_zero i)
  | _ + 1, _, _, 0, _ => rfl
  | n + 1, f, h, i + 1, g => vl_mk n (fun i => f (i + 1)) (fun i => h (i + 1)) i (Nat.lt_of_succ_lt_succ g)

/-- the family r as a point of the group -/
def gr (r : Pt Q) (u : StpBox.Un ratR r) : Cp nl m := (mk m r.h u.h, mk nl r.g u.g)

/-- **the shift by a family r of unit quaternions** -/
theorem sh (B : Cf ratR nl) (x : Cp nl m) (r : Pt Q) (u : StpBox.Un ratR r) (o : Ot ratR nl m r) :
    Pe (pt nl m B ((SliceGp.cfG ratR m).mu x.1 (gr nl m r u).1, (SliceGp.cfG ratR nl).mu x.2 (gr nl m r u).2)) (shf ratR (pt nl m B x) r) := by
  have v : ∀ (n : Nat) (x y : Cf ratR n) i, vl ratR n ((SliceGp.cfG ratR n).mu x y) i = qm ratR (vl ratR n x i) (vl ratR n y i) := fun n x y i => by
    rw [← GaugeAct.ul_vl, GaugeAct.ul_mu]
    show qm ratR (GaugeAct.ul n x i).1 (GaugeAct.ul n y i).1 = _
    rw [GaugeAct.ul_vl, GaugeAct.ul_vl]
  have w : ∀ (n : Nat) (f : Nat → H4 Q) h, (∀ i, n ≤ i → f i = qo ratR) → ∀ i, vl ratR n (mk n f h) i = f i := fun n f h g i => by
    cases Nat.lt_or_ge i n with
    | inl k => exact vl_mk n f h i k
    | inr k => rw [vl_out n _ i k, g i k]
  constructor
  · intro i
    show vl ratR m ((SliceGp.cfG ratR m).mu x.1 (mk m r.h u.h)) i = qm ratR (vl ratR m x.1 i) (r.h i)
    rw [v, w m r.h u.h o.h]
  · intro i
    show qm ratR (qc ratR (vl ratR nl B i)) (vl ratR nl ((SliceGp.cfG ratR nl).mu x.2 (mk nl r.g u.g)) i) = qm ratR (qm ratR (qc ratR (vl ratR nl B i)) (vl ratR nl x.2 i)) (r.g i)
    rw [v, w nl r.g u.g o.g, RectStokes.qm_assoc]

end EnBase
#print axioms EnBase.can
#print axioms EnBase.vl_out
#print axioms EnBase.vl_xt
#print axioms EnBase.oo
#print axioms EnBase.ot
#print axioms EnBase.un
#print axioms EnBase.xt
#print axioms EnBase.en_eq
#print axioms EnBase.vl_mk
#print axioms EnBase.sh
