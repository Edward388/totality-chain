/-
  ym/DelBox — T45, CL1-b3 (Band0, region of BandP, step 47m-12t): the vector between two near points.
  The exchange of ym/ExchNum starts from two points y and o with o = y u(δ).  Here δ is found from the points, with its size.
    ww       the coordinates of a unit quaternion near 1, with 1 as the first entry
    ww_b     they have size at most 2 c for |q - 1| ≤ c, c² ≤ 2
    ww_up    and q is the group element with these coordinates
    del      **two unit points whose entries differ by at most c have a vector δ with entries of size at most 2 c**
    bdel     the same for two points of the box near one base
  Lean 4 core only, no axioms.
-/
import ym.InvBox

namespace DelBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc nr)
open SheetSum (qo)
open PlaqMove (Nb)
open GaugeNear (di)
open PtVec (Pt Ot ph shf)
open StpBox (Un Pe rp up)
open BoxPt (dm xc hc)
open ShiftNear (im)
open VecSol (Vc)

/-- the inverse of 1 + re -/
def jj (q : H4 Q) : Q := invQ (ratR.add ratR.one q.w)
/-- **the coordinates**, with the first entry 1 -/
def ww (q : H4 Q) : H4 Q :=
  ⟨ratR.one, ⟨ratR.add (ratR.mul (jj q) q.v.x) (ratR.mul (jj q) q.v.x), ratR.add (ratR.mul (jj q) q.v.y) (ratR.mul (jj q) q.v.y), ratR.add (ratR.mul (jj q) q.v.z) (ratR.mul (jj q) q.v.z)⟩⟩

theorem ww_o : ww (qo ratR) = qo ratR := by
  unfold ww
  generalize jj (qo ratR) = j
  apply SheetSum.h4_ext <;> (dsimp only [qo]; try lib_ring)

/-- a quaternion near 1 has real part ≥ 0 -/
theorem re0 (q : H4 Q) (u : qn ratR q = ratR.one) (c : Q) (h : Nb ratR ratO (di ratR q (qo ratR)) c) (h2 : ratO.le (ratR.mul c c) (ratR.add ratR.one ratR.one)) : ratO.le ratR.zero q.w := by
  have e1 : qn ratR (di ratR q (qo ratR)) = ratR.add (ratR.add ratR.one (ratR.neg q.w)) (ratR.add ratR.one (ratR.neg q.w)) := CurlMove.qn_m1 ratR q u
  have g := ratO.le_trans _ _ _ h.2 h2
  rw [e1] at g
  refine StpBox.half ratR ratO _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ g) ?_)
  generalize q.w = w
  lib_ring

/-- **their size** -/
theorem ww_b (q : H4 Q) (u : qn ratR q = ratR.one) (c : Q) (h : Nb ratR ratO (di ratR q (qo ratR)) c) (h2 : ratO.le (ratR.mul c c) (ratR.add ratR.one ratR.one)) :
    Nb ratR ratO (im ratR (ww q)) (ratR.add c c) := by
  have w0 := re0 q u c h h2
  have w1 := (TrunStep.wb q u).2
  obtain ⟨j1, j0⟩ := TrunStep.inv1 q.w w0
  have e1 : qn ratR (di ratR q (qo ratR)) = ratR.add (ratR.add ratR.one (ratR.neg q.w)) (ratR.add ratR.one (ratR.neg q.w)) := CurlMove.qn_m1 ratR q u
  have g := h.2
  rw [e1] at g
  have nv : nr ratR q.v = ratR.add ratR.one (ratR.neg (ratR.mul q.w q.w)) := by
    rw [← u]
    unfold TwistGap.qn
    generalize nr ratR q.v = n
    generalize q.w = w
    lib_ring
  have e2 : qn ratR (im ratR (ww q)) = ratR.add (ratR.add (ratR.mul (jj q) (ratR.add ratR.one (ratR.neg q.w))) (ratR.mul (jj q) (ratR.add ratR.one (ratR.neg q.w)))) (ratR.add (ratR.mul (jj q) (ratR.add ratR.one (ratR.neg q.w))) (ratR.mul (jj q) (ratR.add ratR.one (ratR.neg q.w)))) := by
    refine Eq.trans (b := ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (jj q) (jj q)) (nr ratR q.v))) ?_ ?_
    · unfold ww
      generalize jj q = j
      cases q with | mk w v =>
      cases v
      dsimp only [qn, ShiftNear.im, TwistGap.nr, TwistGap.dot]
      lib_ring
    · rw [nv]
      have k : ratR.mul (jj q) (ratR.add ratR.one q.w) = ratR.one := (ratR.mul_comm _ _).trans j1
      generalize jj q = j at k ⊢
      generalize q.w = w at k ⊢
      refine Eq.trans (b := ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul j (ratR.add ratR.one w)) (ratR.mul j (ratR.add ratR.one (ratR.neg w))))) (by lib_ring) ?_
      rw [k]
      lib_ring
  have jl : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (jj q))) := by
    have m := ratO.mul_nonneg _ _ j0 w0
    refine Eq.mp (congrArg (ratO.le ratR.zero) ?_) m
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one q.w) (jj q)) (ratR.neg (jj q))) ?_ (congrArg (fun z => ratR.add z (ratR.neg (jj q))) j1)
    show ratR.mul (jj q) q.w = _
    generalize jj q = j
    generalize q.w = w
    lib_ring
  refine ⟨nn_add ratR ratO _ _ h.1 h.1, ?_⟩
  rw [e2]
  have g' := to_sub ratR ratO _ _ g
  have cc := ratO.mul_nonneg _ _ h.1 h.1
  have m := ratO.mul_nonneg _ _ w1 jl
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ cc cc) (nn_add ratR ratO _ _ g' g')) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ m m) (nn_add ratR ratO _ _ m m))) ?_
  generalize jj q = j
  generalize q.w = w
  lib_ring

section
variable (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (CayLink.sv ratR v) (iv v) = ratR.one) (hl : ratR.add l l = ratR.one)

include hi hl in
/-- **the group element with these coordinates** -/
theorem ww_up (q : H4 Q) (u : qn ratR q = ratR.one) (c : Q) (h : Nb ratR ratO (di ratR q (qo ratR)) c) (h2 : ratO.le (ratR.mul c c) (ratR.add ratR.one ratR.one)) :
    up ratR iv l (im ratR (ww q)) = q :=
  StpBox.up_on ratR iv l hi hl q u (jj q) ((ratR.mul_comm _ _).trans (TrunStep.inv1 q.w (re0 q u c h h2)).1)

variable (nl m : Nat)

include hi hl in
/-- **the vector between two points** -/
theorem del (u u' : Pt Q) (hu : Un ratR u) (hu' : Un ratR u') (o : Ot ratR nl m u) (o' : Ot ratR nl m u') (c : Q) (h2 : ratO.le (ratR.mul c c) (ratR.add ratR.one ratR.one))
    (gh : ∀ v, Nb ratR ratO (di ratR (u'.h v) (u.h v)) c) (gg : ∀ i, Nb ratR ratO (di ratR (u'.g i) (u.g i)) c) :
    ∃ δ : Vc Q (dm nl m), Pe u' (shf ratR u (rp ratR nl m iv l δ)) ∧ (∀ i, Nb ratR ratO (xc ratR nl m δ i) (ratR.add c c)) ∧ (∀ v, Nb ratR ratO (hc ratR nl m δ v) (ratR.add c c)) ∧
      ∀ v, u'.h v = u.h v → hc ratR nl m δ v = FixBase.z0 ratR := by
  have qu : ∀ x y : H4 Q, qn ratR x = ratR.one → qn ratR y = ratR.one → Nb ratR ratO (di ratR y x) c → qn ratR (qm ratR (qc ratR x) y) = ratR.one ∧ Nb ratR ratO (di ratR (qm ratR (qc ratR x) y) (qo ratR)) c := fun x y hx hy h => by
    have hx' : qn ratR (qc ratR x) = ratR.one := (RectStokes.qn_qc ratR x).trans hx
    refine ⟨RectStokes.un_mul ratR _ _ hx' hy, NearStep.nb_e ratR ratO ?_ h⟩
    have e := NearStep.di_l ratR (qc ratR x) y x hx'
    rw [RectStokes.inv_l ratR x hx] at e
    exact e
  have o1 : ww (qm ratR (qc ratR (qo ratR)) (qo ratR)) = qo ratR := by
    rw [EnBase.oo]
    exact ww_o
  let w : Pt Q := ⟨fun v => ww (qm ratR (qc ratR (u.h v)) (u'.h v)), fun i => ww (qm ratR (qc ratR (u.g i)) (u'.g i))⟩
  have ow : Ot ratR nl m w := ⟨fun v g => by
    show ww (qm ratR (qc ratR (u.h v)) (u'.h v)) = _
    rw [o.h v g, o'.h v g]
    exact o1, fun i g => by
    show ww (qm ratR (qc ratR (u.g i)) (u'.g i)) = _
    rw [o.g i g, o'.g i g]
    exact o1⟩
  have ex : ∀ i, xc ratR nl m (ph nl m w) i = im ratR (ww (qm ratR (qc ratR (u.g i)) (u'.g i))) := PtVec.xc_ph ratR nl m w ow
  have eh : ∀ v, hc ratR nl m (ph nl m w) v = im ratR (ww (qm ratR (qc ratR (u.h v)) (u'.h v))) := PtVec.hc_ph ratR nl m w ow
  refine ⟨ph nl m w, ⟨fun v => ?_, fun i => ?_⟩, fun i => ?_, fun v => ?_, fun v e => ?_⟩
  · show u'.h v = qm ratR (u.h v) (up ratR iv l (hc ratR nl m (ph nl m w) v))
    obtain ⟨a, b⟩ := qu _ _ (hu.h v) (hu'.h v) (gh v)
    rw [eh, ww_up iv l hi hl _ a c b h2]
    exact (EnBase.can _ _ (hu.h v)).symm
  · show u'.g i = qm ratR (u.g i) (up ratR iv l (xc ratR nl m (ph nl m w) i))
    obtain ⟨a, b⟩ := qu _ _ (hu.g i) (hu'.g i) (gg i)
    rw [ex, ww_up iv l hi hl _ a c b h2]
    exact (EnBase.can _ _ (hu.g i)).symm
  · obtain ⟨a, b⟩ := qu _ _ (hu.g i) (hu'.g i) (gg i)
    rw [ex]
    exact ww_b _ a c b h2
  · obtain ⟨a, b⟩ := qu _ _ (hu.h v) (hu'.h v) (gh v)
    rw [eh]
    exact ww_b _ a c b h2
  · rw [eh, e, RectStokes.inv_l ratR _ (hu.h v), ww_o]
    rfl
end

section
open SliceGp (Cf vl vl_un)
open EnBase (Cp pt)
variable (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (CayLink.sv ratR v) (iv v) = ratR.one) (hl : ratR.add l l = ratR.one) (nl m : Nat)

include hi hl in
/-- **two points of the box with the same time links near one base** -/
theorem bdel (B : Cf ratR nl) (x x' : Cp nl m) (e : x'.1 = x.1) (c : Q) (c0 : ratO.le ratR.zero c) (h2 : ratO.le (ratR.mul (ratR.add c c) (ratR.add c c)) (ratR.add ratR.one ratR.one))
    (g : ∀ i, i < nl → Nb ratR ratO (di ratR (vl ratR nl x.2 i) (vl ratR nl B i)) c) (g' : ∀ i, i < nl → Nb ratR ratO (di ratR (vl ratR nl x'.2 i) (vl ratR nl B i)) c) :
    ∃ δ : Vc Q (dm nl m), Pe (pt nl m B x') (shf ratR (pt nl m B x) (rp ratR nl m iv l δ)) ∧ (∀ i, Nb ratR ratO (xc ratR nl m δ i) (ratR.add (ratR.add c c) (ratR.add c c))) ∧
      ∀ v, hc ratR nl m δ v = FixBase.z0 ratR := by
  have cc := nn_add ratR ratO _ _ c0 c0
  obtain ⟨δ, p, a, _, z⟩ := del iv l hi hl nl m (pt nl m B x) (pt nl m B x') (EnBase.un nl m B x) (EnBase.un nl m B x') (EnBase.ot nl m B x) (EnBase.ot nl m B x') (ratR.add c c) h2
    (fun v => by
      show Nb ratR ratO (di ratR (vl ratR m x'.1 v) (vl ratR m x.1 v)) _
      rw [e]
      exact GaugeNear.di_0 ratR ratO _ _ cc)
    (fun i => by
      have uB : qn ratR (qc ratR (vl ratR nl B i)) = ratR.one := (RectStokes.qn_qc ratR _).trans (vl_un ratR nl B i)
      refine NearStep.nb_e ratR ratO (NearStep.di_l ratR _ (vl ratR nl x'.2 i) (vl ratR nl x.2 i) uB) ?_
      cases Nat.lt_or_ge i nl with
      | inl k => exact NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ (g' i k) (NearStep.nb_e ratR ratO (NearStep.di_s ratR _ _) (g i k))
      | inr k =>
        rw [EnBase.vl_out nl x'.2 i k, EnBase.vl_out nl x.2 i k]
        exact GaugeNear.di_0 ratR ratO _ _ cc)
  exact ⟨δ, p, a, fun v => z v (by
    show vl ratR m x'.1 v = vl ratR m x.1 v
    rw [e])⟩
end

end DelBox
#print axioms DelBox.ww_o
#print axioms DelBox.re0
#print axioms DelBox.ww_b
#print axioms DelBox.ww_up
#print axioms DelBox.del
#print axioms DelBox.bdel
