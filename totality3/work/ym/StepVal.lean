/-
  ym/StepVal — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 5): one step of the kernel of the box against the
  kernel Wt of ym/SliceLoss, for which the loss is bounded in ym/TruncGo.
    shift     for |z| ≤ M and all large N the truncated exponentials e(z + M) and e(M) e(z) are within a factor 2 of each other
    act_ax    the action of ym/LatKer at the coupling g is the action ax with a = 2 g and b = g, the time links acting as a gauge transformation
    val_eq    **the value of the kernel of the box is the sum over the time links of e(ax)**, for an exact sum of large degree
    step2     **so e(M) times this kernel and Wt are within a factor 2 of each other**, for all large orders of truncation
  The factor does not depend on the configurations.  Lean 4 core only, no axioms.
-/
import ym.KerSum
import ym.NuCode
import ym.TruncGo

namespace StepVal

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv
open UVRec (to_sub of_sub of_cert nn_add)
open GaussSum CellLoss FlatStep GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct TrunStep SliceLoss HaarSum KerSum
open TwistGap (H4 qm qc)
open RectStokes (qm_assoc qc_qm)
open StepCost (S)
open CubLink (DegLe)
open ChiExp (Exa)
open SliceKer (cat)
open LatKer (ss ss_ext Pq tm ta re4 ker Fk act_val)
open BoxKer (Tr In up3 up3_in si sts3 sts3_in pl3 pl3_all)
open TwistBox (rg rg_lt fm)
open SliceTree (sL tL Lb Pb nu nu_lt sL_nu tL_nu links closed)
open NuCode (Pn Tn pn_lt tn_lt)
open GBox (ss_fm)
open UnitAct (lq)
open ExpGain (ex)
open ExpRat (cfQ)
open RadMom (ab)

/-! ## the shift of the action -/

theorem ex_ge (N : Nat) (x : Q) (hx : ratO.le ratR.zero x) : ratO.le ratR.one (ex N x) := by
  have h := ex_up x hx 0 N
  rw [Nat.zero_add] at h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h
  show ratR.one = ratR.add ratR.zero (ratR.mul ratR.one ratR.one)
  lib_ring

theorem near2 (P E h : Q) (hh : ratR.add h h = ratR.one) (h0 : ratO.le ratR.zero h) (E1 : ratO.le ratR.one E) (a : ratO.le (ratR.add P (ratR.neg E)) h) (b : ratO.le (ratR.neg (ratR.add P (ratR.neg E))) h) :
    ratO.le E (ratR.mul (ratR.add ratR.one ratR.one) P) ∧ ratO.le P (ratR.mul (ratR.add ratR.one ratR.one) E) := by
  have e1 := to_sub ratR ratO _ _ E1
  have a1 := to_sub ratR ratO _ _ a
  have b1 := to_sub ratR ratO _ _ b
  constructor
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b1 b1) e1) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.add P P) (ratR.neg E)) (ratR.add (ratR.add h h) (ratR.neg ratR.one))) ?_ (by lib_ring)
    rw [hh]
    lib_ring
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a1 h0) e1) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.add E E) (ratR.neg P)) (ratR.add (ratR.add h h) (ratR.neg ratR.one))) ?_ (by lib_ring)
    rw [hh]
    lib_ring

/-- **the shift by a constant** -/
theorem shift (M : Q) (hM : ratO.le ratR.zero M) : ∃ N0, ∀ j z, ab ratR ratO z M → ratO.le ratR.zero (ratR.add z M) →
    ratO.le (ex (N0 + j) (ratR.add z M)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ex (N0 + j) M) (ex (N0 + j) z))) ∧
    ratO.le (ratR.mul (ex (N0 + j) M) (ex (N0 + j) z)) (ratR.mul (ratR.add ratR.one ratR.one) (ex (N0 + j) (ratR.add z M))) := by
  have hf0 : RpTwist.hf ≠ ratR.zero := fun e => by
    have h := RpTwist.hf2
    rw [e, ratR.zero_add] at h
    exact ExpRat.one_ne h.symm
  obtain ⟨N0, h0⟩ := TruncErr.T_small M RpTwist.hf (BoxConv.nn0 hM) (BoxConv.nn0 RpTwist.hf_nn) hf0 1
  refine ⟨N0, fun j z hz hp => ?_⟩
  have t : ratO.le (TrunProd.Er (N0 + j) (1 + 1) (fun _ => M)) RpTwist.hf := h0 j
  have hb : ∀ i, ab ratR ratO ((fun i => cond (Nat.beq i 0) z M) i) ((fun _ => M) i) := fun i => by
    cases i with
    | zero => exact hz
    | succ i => exact TrunProd.ab_self M hM
  have p := TrunProd.prod_close (N0 + j) (1 + 1) (fun i => cond (Nat.beq i 0) z M) (fun _ => M) hb
  have e : TrunProd.Er (N0 + j) (1 + 1) (fun i => cond (Nat.beq i 0) z M) = ratR.add (ratR.mul (ex (N0 + j) M) (ex (N0 + j) z)) (ratR.neg (ex (N0 + j) (ratR.add z M))) := by
    show ratR.add (ratR.mul (ratR.mul ratR.one (ex (N0 + j) z)) (ex (N0 + j) M)) (ratR.neg (ex (N0 + j) (ratR.add (ratR.add ratR.zero z) M))) = _
    rw [ratR.zero_add]
    generalize ex (N0 + j) z = x1
    generalize ex (N0 + j) M = x2
    generalize ex (N0 + j) (ratR.add z M) = x3
    lib_ring
  rw [e] at p
  exact near2 _ _ RpTwist.hf RpTwist.hf2 RpTwist.hf_nn (ex_ge _ _ hp) (ratO.le_trans _ _ _ p.1 t) (ratO.le_trans _ _ _ p.2 t)

/-! ## the action -/

theorem sm_ss {A : Type} (f : A → Q) : ∀ l : List A, sm ratR f l = ss f l
  | [] => rfl
  | a :: l => congrArg (ratR.add (f a)) (sm_ss f l)

/-- a factor in front of a sum over lists of lists -/
theorem fmc {X Y Y' : Type} (c : Q) (F : Y → Q) (u : Y' → Q) (H : X → List Y) (H' : X → List Y') : ∀ l : List X, (∀ x, x ∈ l → ss F (H x) = ratR.mul c (ss u (H' x))) →
    ss F (fm H l) = ratR.mul c (ss u (fm H' l))
  | [], _ => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | x :: l, h => by
    have i := fmc c F u H H' l (fun y hy => h y (List.Mem.tail _ hy))
    rw [ss_fm, ss_fm] at i ⊢
    show ratR.add (ss F (H x)) (ss (fun a => ss F (H a)) l) = ratR.mul c (ratR.add (ss u (H' x)) (ss (fun a => ss u (H' a)) l))
    rw [i, h x (List.Mem.head _)]
    generalize ss u (H' x) = a
    generalize ss (fun a => ss u (H' a)) l = b
    lib_ring
theorem one1 {Y Y' : Type} (c : Q) (F : Y → Q) (u : Y' → Q) (y : Y) (y' : Y') (h : F y = ratR.mul c (u y')) : ss F [y] = ratR.mul c (ss u [y']) := by
  show ratR.add (F y) ratR.zero = ratR.mul c (ratR.add (u y') ratR.zero)
  rw [h]
  generalize u y' = a
  lib_ring

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q)

theorem up_eq (f : Nat → H4 Q) : ss (tm g f) (Pn L m) = ratR.mul g (up ratR (Pb L m) f) := by
  unfold FlatStep.up
  rw [sm_ss]
  refine fmc g _ _ _ _ _ (fun z _ => fmc g _ _ _ _ _ (fun p _ => one1 g _ _ _ _ ?_))
  show ratR.mul (ratR.mul g ratR.one) (re4 (f (nu L m z p.1)) (f (nu L m (up3 L z p.1) p.2)) (f (nu L m (up3 L z p.2) p.1)) (f (nu L m z p.2))) =
    ratR.mul g (re4 (f (nu L m z p.1)) (f (nu L m (up3 L z p.1) p.2)) (f (nu L m (up3 L z p.2) p.1)) (f (nu L m z p.2)))
  generalize re4 (f (nu L m z p.1)) (f (nu L m (up3 L z p.1) p.2)) (f (nu L m (up3 L z p.2) p.1)) (f (nu L m z p.2)) = r
  lib_ring

/-- a temporal plaquette -/
theorem tmp (x y s t : H4 Q) : re4 x t y s = S ratR x (qm ratR (qm ratR s y) (qc ratR t)) := by
  unfold re4 S
  rw [qc_qm, qc_qm, TorusComb.qcc]
  repeat rw [qm_assoc]

include hV in
theorem tp_eq (t : Cf ratR (m + 1)) (x y : Cf ratR (m + m + 3 + m)) :
    ss (ta g (enc (m + 1) t) (enc (m + m + 3 + m) x) (enc (m + m + 3 + m) y)) (Tn L m) =
      ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (tp ratR (Lb L m) (vl ratR (m + m + 3 + m) x) (vl ratR (m + m + 3 + m) (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y))) := by
  unfold tp
  rw [sm_ss]
  refine fmc _ _ _ _ _ _ (fun z hz => fmc _ _ _ _ _ _ (fun μ hμ => one1 _ _ _ _ _ ?_))
  have iz := sts3_in L z hz
  have h3 := rg_lt _ _ hμ
  show ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (re4 (lq (enc (m + m + 3 + m) x) (nu L m z μ)) (lq (enc (m + 1) t) (si L (up3 L z μ))) (lq (enc (m + m + 3 + m) y) (nu L m z μ)) (lq (enc (m + 1) t) (si L z))) = _
  rw [vl_ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y _ (nu_lt L m hV z iz μ h3), sL_nu L m hV z iz μ h3, tL_nu L m hV z iz μ h3, lq_enc, lq_enc, lq_enc, lq_enc, tmp]

include hV in
/-- the plaquettes of a slice do not see a gauge transformation -/
theorem up_ga (t : Cf ratR (m + 1)) (z : Cf ratR (m + m + 3 + m)) :
    FlatStep.up ratR (Pb L m) (vl ratR (m + m + 3 + m) (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t z)) = FlatStep.up ratR (Pb L m) (vl ratR (m + m + 3 + m) z) := sm_cgm _ _ _ (fun p hp => by
  have u : ∀ i, TwistGap.qn ratR (vl ratR (m + 1) t i) = ratR.one := vl_un ratR (m + 1) t
  obtain ⟨l1, l2, l3, l4, c1, c2, c3, c4⟩ := closed L m hV p hp
  unfold pl
  rw [vl_ga _ _ _ _ t z _ l1, vl_ga _ _ _ _ t z _ l2, vl_ga _ _ _ _ t z _ l3, vl_ga _ _ _ _ t z _ l4, c1, c2, c3, c4]
  exact pe _ _ _ _ _ _ _ _ (u _) (u _) (u _) (u _))

include hV in
/-- **the action** -/
theorem act_ax (t : Cf ratR (m + 1)) (x y : Cf ratR (m + m + 3 + m)) :
    ratR.add (ss (tm g (lq (enc (m + m + 3 + m) x))) (Pn L m)) (ratR.add (ss (tm g (lq (enc (m + m + 3 + m) y))) (Pn L m)) (ss (ta g (enc (m + 1) t) (enc (m + m + 3 + m) x) (enc (m + m + 3 + m) y)) (Tn L m))) =
      ax ratR (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (m + m + 3 + m) x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y) := by
  have ue : ∀ z : Cf ratR (m + m + 3 + m), FlatStep.up ratR (Pb L m) (lq (enc (m + m + 3 + m) z)) = FlatStep.up ratR (Pb L m) (vl ratR (m + m + 3 + m) z) := fun z => sm_cgm _ _ _ (fun p _ => by
    unfold pl
    rw [lq_enc, lq_enc, lq_enc, lq_enc])
  rw [up_eq, up_eq, ue, ue, tp_eq L m hV g t x y]
  unfold ax ac
  rw [up_ga L m hV t y]
  generalize FlatStep.up ratR (Pb L m) (vl ratR (m + m + 3 + m) x) = a1
  generalize FlatStep.up ratR (Pb L m) (vl ratR (m + m + 3 + m) y) = a2
  generalize tp ratR (Lb L m) (vl ratR (m + m + 3 + m) x) (vl ratR (m + m + 3 + m) (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y)) = a3
  lib_ring

/-- the kernel of the box in the numbering nu -/
def Kn (N : Nat) : MP := ker (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m)

variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : Exa w l D) (N : Nat) (hD : DegLe D (Fk (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m)))

include hV hx hD in
/-- **the value of the kernel of the box** -/
theorem val_eq (x y : Cf ratR (m + m + 3 + m)) : ratR.mul (cfQ N) (val (m + m + 3 + m) (Kn L m g N) x y) =
    I ratR (wn w (m + 1)) (ln l (m + 1)) (fun t => ex N (ax ratR (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (m + m + 3 + m) x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y))) := by
  have e : val (m + m + 3 + m) (Kn L m g N) x y = _ := iL_sum w l D hx (cat [enc (m + m + 3 + m) x, enc (m + m + 3 + m) y]) (m + 1) _ hD
  rw [e, ← I_c]
  refine I_cg ratR _ _ _ _ (fun t => ?_)
  show ratR.mul (cfQ N) (evC SU2.N (Fk (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m)) (enc (m + 1) t ++ (enc (m + m + 3 + m) x ++ (enc (m + m + 3 + m) y ++ [])))) = _
  rw [SliceKer.apnil, act_val (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m) (pn_lt L m hV) (tn_lt L m hV) _ _ _ (enc_len _ t) (enc_len _ x) (enc_len _ y) (enc_uc _ t) (enc_uc _ x) (enc_uc _ y),
    act_ax L m hV g t x y, TrBox.e_norm]
  rfl
end

/-! ## the two kernels -/

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q) (hg : ratO.le ratR.zero g)

/-- the bound of the action -/
def Mg : Q := Mx (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m)

include hV hg in
/-- **one step: e(M) times the kernel of the box and Wt are within a factor 2** -/
theorem step2 : ∃ N0, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D → ∀ x y : Cf ratR (m + m + 3 + m),
    ratO.le (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (N0 + j) w l x y)
      (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ex (N0 + j) (Mg L m g)) (ratR.mul (cfQ (N0 + j)) (val (m + m + 3 + m) (Kn L m g (N0 + j)) x y)))) ∧
    ratO.le (ratR.mul (ex (N0 + j) (Mg L m g)) (ratR.mul (cfQ (N0 + j)) (val (m + m + 3 + m) (Kn L m g (N0 + j)) x y)))
      (ratR.mul (ratR.add ratR.one ratR.one) (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (N0 + j) w l x y)) := by
  have a0 : ratO.le ratR.zero (ratR.mul g (ratR.add ratR.one ratR.one)) := ratO.mul_nonneg _ _ hg LimLe.two_pos.1
  have b := fun x y => ax_bd (m + m + 3 + m) (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) a0 hg x y
  have M0 : ratO.le ratR.zero (Mg L m g) := by
    have h := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (CellPick.cn_nn (Lb L m).length)) (ratO.mul_nonneg _ _ hg (nn_add ratR ratO _ _ (CellPick.cn_nn (Pb L m).length) (CellPick.cn_nn (Pb L m).length)))
    exact h
  obtain ⟨N0, hN⟩ := shift (Mg L m g) M0
  refine ⟨N0, fun j => ?_⟩
  obtain ⟨D0, hD0⟩ := dg_ex (Fk (m + 1) (m + m + 3 + m) (N0 + j) g (Pn L m) (Tn L m))
  refine ⟨D0, fun D w l hD w0 hx x y => ?_⟩
  have ov := wn_nn w w0 (m + 1)
  have q : ∀ t : Cf ratR (m + 1), _ := fun t => by
    obtain ⟨b1, b2⟩ := b x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y)
    refine hN j (ax ratR (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (m + m + 3 + m) x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y)) ⟨?_, ?_⟩ b1
    · refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b2) ?_
      unfold Mg
      generalize ax ratR (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (m + m + 3 + m) x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y) = z
      generalize Mx (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) = z'
      lib_ring
    · refine of_cert ratR ratO _ _ _ b1 ?_
      unfold Mg
      generalize ax ratR (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (m + m + 3 + m) x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y) = z
      generalize Mx (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) = z'
      lib_ring
  have e1 : Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (N0 + j) w l x y =
      I ratR (wn w (m + 1)) (ln l (m + 1)) (fun t => ex (N0 + j) (ratR.add (ax ratR (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (m + m + 3 + m) x (ga (m + 1) (m + m + 3 + m) (sL L m) (tL L m) t y)) (Mg L m g))) :=
    I_cg ratR _ _ _ _ (fun t => TruncGo.ve_e (m + m + 3 + m) _ g (Lb L m) (Pb L m) (N0 + j) x _)
  rw [val_eq L m hV g w l D hx (N0 + j) (dg_le D0 D hD _ hD0) x y, e1, ← I_c, ← I_c, ← I_c]
  exact ⟨I_mo ratR ratO _ _ ov _ _ (fun t => (q t).1), I_mo ratR ratO _ _ ov _ _ (fun t => (q t).2)⟩
end

end StepVal

#print axioms StepVal.shift
#print axioms StepVal.act_ax
#print axioms StepVal.val_eq
#print axioms StepVal.step2
