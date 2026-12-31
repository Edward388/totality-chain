/-
  ym/StpBox — T45, CL1-b3 (Band0, region of BandP, step 47m-11z): the step inequality of ym/ReachSwap for the energy of the lattice along a classical path.
  The points of a slice are moved by right products with unit quaternions whose coordinates are those of the classical path.
    up       the unit quaternion with a given coordinate (ym/CayLink, half of the vector); up_ok its error, up_ng the inverse, up_z the unit, up_on every
             unit quaternion q with 1 + re q invertible
    rs       the shift with the coordinates δ satisfies the hypotheses of ym/PtVec.rem
    ft_bd    the last term of the exchange has one bound for all times and all points of unit quaternions
    stp      **the step inequality at all times ≤ N along a classical path of N + 1 steps**, for kernels which are near 1 only on points with links near 1,
             with the constant (1 + 2 ε') ex(4 ε) ϑ², ε above the two remainders of ym/PtVec
  The kernels are abstract: that the kernel of the box is 0 or near outside the small points is a hypothesis here, and so is the bound of the path.
  Lean 4 core only, no axioms.
-/
import ym.LinBd
import ym.BoxCls
import ym.GenLast
import ym.ChartGrid
import ym.PolyLoss

namespace StpBox

open YMChain UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open QBinom hiding sumN
open GaussSum (sm)
open RadMom (ab ab_add ab_nn)
open FixBase (z0)
open StepForm (Ix cfg tq px py Ts Mc)
open StepRev (bs)
open VecSol (Vc Ln co ze)
open ClassPath (Lb)
open GenSwap (Bl)
open GenLast (Pp Rr)
open BoxPt (dm hc xc pv)
open CayLink (sv cy cy_un cy_on)
open PtVec (Pt ph En shf Rs Tw Ee)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## the unit quaternion with a given coordinate -/

section
variable (iv : V3 R → R) (l : R)

def hv (q : H4 R) : V3 R := ⟨K.mul l q.v.x, K.mul l q.v.y, K.mul l q.v.z⟩
def up (q : H4 R) : H4 R := cy K (hv K l q) (iv (hv K l q))

variable (hi : ∀ v, K.mul (sv K v) (iv v) = K.one) (i0 : ∀ v, O.le K.zero (iv v)) (hl : K.add l l = K.one)

include hi in
theorem up_un (q : H4 R) : qn K (up K iv l q) = K.one := cy_un K _ _ (hi _)

include hi in
theorem iu (v : V3 R) (j : R) (h : K.mul (sv K v) j = K.one) : iv v = j := by
  have a : iv v = K.mul (iv v) (K.mul (sv K v) j) := by
    rw [h]
    lib_ring
  have b : K.mul (iv v) (K.mul (sv K v) j) = K.mul (K.mul (sv K v) (iv v)) j := by lib_ring
  rw [a, b, hi, K.one_mul]

include hl in
theorem dbl (x : R) : K.add (K.mul l x) (K.mul l x) = x := by
  refine Eq.trans (b := K.mul (K.add l l) x) (by lib_ring) ?_
  rw [hl, K.one_mul]

include hl in
theorem tv_hv (q : H4 R) (w : q.w = K.zero) : ShiftNear.tv K (hv K l q) = q := by
  cases q with | mk w' v =>
  cases v with | mk x y z =>
  have w0 : w' = K.zero := w
  show (⟨K.zero, ⟨K.add (K.mul l x) (K.mul l x), K.add (K.mul l y) (K.mul l y), K.add (K.mul l z) (K.mul l z)⟩⟩ : H4 R) = _
  rw [dbl K l hl, dbl K l hl, dbl K l hl, w0]

theorem half (z : R) (h : O.le K.zero (K.add z z)) : O.le K.zero z := by
  cases O.le_total K.zero z with
  | inl a => exact a
  | inr a => exact O.le_trans _ _ _ h (of_cert K O _ _ _ (to_sub K O _ _ a) (by lib_ring))

theorem qn_tv (v : V3 R) : qn K (ShiftNear.tv K v) = K.add (K.add (nr K v) (nr K v)) (K.add (nr K v) (nr K v)) := by
  cases v with | mk x y z =>
  dsimp only [qn, nr, dot, ShiftNear.tv]
  lib_ring

include hi i0 hl in
/-- **the unit quaternion near a coordinate** -/
theorem up_ok (a : R) (a0 : O.le K.zero a) (q : H4 R) (w : q.w = K.zero) (h : Nb K O q (K.add a a)) :
    Sm K O (K.add a a) (up K iv l q) ∧ Nb K O (qa K (m1 K (up K iv l q)) (qg K q)) (K.add (K.mul a a) (K.mul a a)) ∧ Nb K O q (K.add a a) := by
  have t := tv_hv K l hl q w
  have n : O.le (nr K (hv K l q)) (K.mul a a) := by
    have e := h.2
    rw [← t, qn_tv] at e
    have e' := to_sub K O _ _ e
    generalize nr K (hv K l q) = x at e' ⊢
    have z : O.le K.zero (K.add (K.add (K.add (K.mul a a) (K.neg x)) (K.add (K.mul a a) (K.neg x))) (K.add (K.add (K.mul a a) (K.neg x)) (K.add (K.mul a a) (K.neg x)))) :=
      Eq.mp (congrArg (O.le K.zero) (by lib_ring)) e'
    exact of_cert K O _ _ _ (half K O _ (half K O _ z)) (by lib_ring)
  have s := ShiftNear.cy_err K O (hv K l q) (iv (hv K l q)) (K.mul a a) (hi _) (i0 _) n
  rw [t] at s
  exact ⟨ShiftNear.cy_sm K O (hv K l q) _ a (hi _) (i0 _) a0 n, s, h⟩

include hi in
theorem up_ng (q : H4 R) : up K iv l (qg K q) = qc K (up K iv l q) := by
  have n : nr K (hv K l (qg K q)) = nr K (hv K l q) := by
    cases q with | mk w v =>
    cases v with | mk x y z =>
    dsimp only [nr, dot, hv, qg, ng]
    lib_ring
  have e : iv (hv K l (qg K q)) = iv (hv K l q) := iu K iv hi _ _ (by
    unfold sv
    rw [n]
    exact hi _)
  unfold up cy
  rw [e, n]
  cases q with | mk w v =>
  cases v with | mk x y z =>
  apply h4_ext <;> (dsimp only [qc, hv, qg, ng]; try lib_ring)

include hi in
/-- **the shift back** -/
theorem back (g q : H4 R) : qm K (qm K g (up K iv l q)) (up K iv l (qg K q)) = g := by
  rw [up_ng K iv l hi, qm_assoc, inv_r K _ (up_un K iv l hi q), qm_one]

include hi in
theorem up_z : up K iv l (z0 K) = qo K := by
  have e : iv (hv K l (z0 K)) = K.one := iu K iv hi _ _ (by
    dsimp only [sv, nr, dot, hv, z0]
    lib_ring)
  unfold up cy
  rw [e]
  apply h4_ext <;> (dsimp only [nr, dot, hv, z0, qo]; lib_ring)

include hi hl in
/-- **every unit quaternion away from − 1** -/
theorem up_on (q : H4 R) (u : qn K q = K.one) (j : R) (hj : K.mul j (K.add K.one q.w) = K.one) :
    up K iv l (ShiftNear.tv K ⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩) = q := by
  have c := cy_on K q u j l hj hl
  have h : hv K l (ShiftNear.tv K ⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩) = ⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩ := by
    have d : ∀ x, K.mul l (K.add x x) = x := fun x => Eq.trans (by lib_ring) (dbl K l hl x)
    show (⟨K.mul l (K.add (K.mul j q.v.x) (K.mul j q.v.x)), K.mul l (K.add (K.mul j q.v.y) (K.mul j q.v.y)), K.mul l (K.add (K.mul j q.v.z) (K.mul j q.v.z))⟩ : V3 R) = _
    rw [d, d, d]
  have i : iv ⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩ = K.mul l (K.add K.one q.w) := iu K iv hi _ _ (by
    have cw : K.mul (K.mul l (K.add K.one q.w)) (K.add K.one (K.neg (nr K (⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩ : V3 R)))) = q.w := congrArg H4.w c
    unfold sv
    generalize nr K (⟨K.mul j q.v.x, K.mul j q.v.y, K.mul j q.v.z⟩ : V3 R) = n at cw ⊢
    have d := dbl K l hl (K.add K.one q.w)
    generalize K.mul l (K.add K.one q.w) = i at cw d ⊢
    refine Eq.trans (b := K.add (K.add i i) (K.neg (K.mul i (K.add K.one (K.neg n))))) (by lib_ring) ?_
    rw [cw, d]
    lib_ring)
  unfold up
  rw [h, i]
  exact c
end

/-! ## the shift of a point -/

variable (nl m : Nat)

section
variable (iv : V3 R → R) (l : R)

/-- the group elements with the coordinates δ -/
def rp (δ : Vc R (dm nl m)) : Pt R := ⟨fun v => up K iv l (hc K nl m δ v), fun i => up K iv l (xc K nl m δ i)⟩

/-- the coordinates are of size 2 a -/
structure Sh (a : R) (δ : Vc R (dm nl m)) : Prop where
  h : ∀ v, Nb K O (hc K nl m δ v) (K.add a a)
  g : ∀ i, Nb K O (xc K nl m δ i) (K.add a a)

theorem sh_ng (a : R) (δ : Vc R (dm nl m)) (h : Sh K O nl m a δ) : Sh K O nl m a (VecSol.ng K _ δ) :=
  ⟨fun v => by
    unfold BoxPt.hc
    rw [BoxPt.pv_ng]
    exact BaseNear.nb_qg K O _ _ (h.h v), fun i => by
    rw [BoxPt.xc_ng]
    exact BaseNear.nb_qg K O _ _ (h.g i)⟩

variable (hi : ∀ v, K.mul (sv K v) (iv v) = K.one) (i0 : ∀ v, O.le K.zero (iv v)) (hl : K.add l l = K.one)
include hi i0 hl in
theorem rs (a : R) (a0 : O.le K.zero a) (δ : Vc R (dm nl m)) (h : Sh K O nl m a δ) : Rs K O nl m (K.add a a) (K.add (K.mul a a) (K.mul a a)) (K.add a a) (rp K nl m iv l δ) δ :=
  ⟨fun v => up_ok K O iv l hi i0 hl a a0 _ rfl (h.h v), fun i => up_ok K O iv l hi i0 hl a a0 _ (BoxCls.xc_w K nl m δ i) (h.g i)⟩
end

/-- the same point -/
structure Pe (u v : Pt R) : Prop where
  h : ∀ i, u.h i = v.h i
  g : ∀ i, u.g i = v.g i
/-- unit quaternions -/
structure Un (u : Pt R) : Prop where
  h : ∀ i, qn K (u.h i) = K.one
  g : ∀ i, qn K (u.g i) = K.one

section
variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

theorem en_cg (u u' v v' : Pt R) (e : Pe u u') (f : Pe v v') : En K X a b n s t L P Tr u v = En K X a b n s t L P Tr u' v' := by
  have c : ∀ i, cfg v.h u.g v.g i = cfg v'.h u'.g v'.g i := fun i => match i with
    | Sum.inl w => f.h w
    | Sum.inr (Sum.inl w) => e.g w
    | Sum.inr (Sum.inr w) => f.g w
  have d : ∀ q, pl K (mv K (bs K X) (cfg v.h u.g v.g)) q = pl K (mv K (bs K X) (cfg v'.h u'.g v'.g)) q := fun q => by
    unfold pl mv
    rw [c, c, c, c]
  have e1 : Ts K a b s t L P (pl K (mv K (bs K X) (cfg v.h u.g v.g))) = Ts K a b s t L P (pl K (mv K (bs K X) (cfg v'.h u'.g v'.g))) := by
    unfold Ts
    rw [CellLoss.sm_cg K _ _ d (L.map (tq s t)), CellLoss.sm_cg K _ _ d (P.map px), CellLoss.sm_cg K _ _ d (P.map py)]
  have e2 : Tw K n Tr (fun i => ShiftNear.im K (cfg v.h u.g v.g i)) = Tw K n Tr (fun i => ShiftNear.im K (cfg v'.h u'.g v'.g i)) := by
    unfold Tw
    rw [CellLoss.sm_cg K _ _ (fun i : Nat => congrArg (fun q => qn K (ShiftNear.im K q)) (c (Sum.inr (Sum.inl i)))) Tr,
      CellLoss.sm_cg K _ _ (fun i : Nat => congrArg (fun q => qn K (ShiftNear.im K q)) (c (Sum.inr (Sum.inr i)))) Tr]
  unfold En Ee
  rw [e1, e2]
end

/-! ## the last term is linear -/

section
variable {d : Nat} {B C D : Vc R d → Vc R d → R} (bB : Lb K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) B)
  (bD : Lb K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) D) (bC : Bl K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) C)

include bB bC in
theorem ln_p (i k : Vc R d) : Ln K d (Pp K B C i k) where
  a := fun x y => by
    unfold Pp FormSwap.tw
    rw [bB.bi.ar, bC.al]
    lib_ring
  s := fun c x => by
    unfold Pp FormSwap.tw
    rw [bB.sr, bC.sl]
    lib_ring
  z := by
    unfold Pp FormSwap.tw
    rw [bB.zr, bC.zl]
    lib_ring
include bD bC in
theorem ln_r (i k : Vc R d) : Ln K d (fun v => K.neg (Rr K C D i k v)) where
  a := fun x y => by
    unfold Rr FormSwap.tw
    rw [bD.bi.ar, bC.ar]
    lib_ring
  s := fun c x => by
    unfold Rr FormSwap.tw
    rw [bD.sr, bC.sr]
    lib_ring
  z := by
    unfold Rr FormSwap.tw
    rw [bD.zr, bC.zr]
    lib_ring
include bD bC in
theorem rr_z (v : Vc R d) : K.neg (Rr K C D (ze K d) (ze K d) v) = K.zero := by
  unfold Rr FormSwap.tw
  rw [bC.zl, bD.bi.sy, bD.zr]
  lib_ring
end

/-- every plaquette of the slice near 1 -/
def Fl (X : Nat → H4 R) (P : List (Nat × Nat × Nat × Nat)) (p : R) : Prop := ∀ q, q ∈ P → Nb K O (m1 K (plq K X q)) p

theorem le_ex (a b : Nat) (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, e⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ e⟩

end StpBox

namespace StpBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn)
open RadMom (ab ab_add ab_nn)
open ClassPath (Lb)
open GenSwap (Bl E3)
open GenLast (ft)
open VecSol (Vc ze)
open BoxPt (dm Af Cf Df lA lC lD)
open CayLink (sv)
open PtVec (Pt ph En Er Nr Qu shf)
open NearQuad (four)
open ExpSwap (Bd)
open ExpGain (ex)

variable (nl m : Nat)

/-- **one bound for the last terms** -/
theorem ft_bd {B C D : Vc Q (dm nl m) → Vc Q (dm nl m) → Q} (bB : Lb ratR (VecSol.ad ratR _) (VecSol.ng ratR _) (VecSol.sc ratR _) (ze ratR _) B)
    (bD : Lb ratR (VecSol.ad ratR _) (VecSol.ng ratR _) (VecSol.sc ratR _) (ze ratR _) D) (bC : Bl ratR (VecSol.ad ratR _) (VecSol.ng ratR _) (VecSol.sc ratR _) (ze ratR _) C)
    (h : Nat → Vc Q (dm nl m)) (N : Nat) (hz : ∀ k, h (N + 1 + k) = ze ratR _) :
    ∃ F, ratO.le ratR.zero F ∧ ∀ t u u', Un ratR u → Un ratR u' → ab ratR ratO (ft B C D h t (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m u) (VecSol.ng ratR _ (ph nl m u'))) (h t))) F := by
  have o1 := GaussPos.one_nn ratR ratO
  have L : ∀ t, VecSol.Ln ratR (dm nl m) (ft B C D h t) := fun t => match t with
    | 0 => ln_p ratR bB bC _ _
    | t + 1 => ln_r ratR bD bC _ _
  obtain ⟨F, F0, hF⟩ := LinBd.fam ratR ratO (fun t b => ∀ u u', Un ratR u → Un ratR u' → ab ratR ratO (ft B C D h t (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m u) (VecSol.ng ratR _ (ph nl m u'))) (h t))) b)
    (fun t b c g l u u' p p' => LinBd.ab_mo ratR ratO _ _ _ (g u u' p p') l) (fun t => by
      obtain ⟨B1, B0, hB⟩ := LinBd.li ratR ratO _ _ (L t)
      obtain ⟨b, b0, hb⟩ := LinBd.ab_ex ratR ratO (ft B C D h t (h t))
      refine ⟨ratR.add (ratR.add B1 B1) b, nn_add ratR ratO _ _ (nn_add ratR ratO _ _ B0 B0) b0, fun u u' p p' => ?_⟩
      rw [(L t).a, (L t).a]
      refine ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ (hB _ (LinBd.ph1 ratR ratO PolyLoss.rtQ o1 nl m u p.h p.g)) (hB _ (fun i => ?_))) hb
      rw [BoxPt.co_ng]
      exact LinBd.ab_ng ratR ratO _ _ (LinBd.ph1 ratR ratO PolyLoss.rtQ o1 nl m u' p'.h p'.g i)) (N + 2)
  refine ⟨F, F0, fun t u u' p p' => ?_⟩
  cases t with
  | zero => exact hF 0 (Nat.succ_pos _) u u' p p'
  | succ s =>
    cases Nat.lt_or_ge s (N + 1) with
    | inl g => exact hF (s + 1) (Nat.succ_lt_succ g) u u' p p'
    | inr g =>
      obtain ⟨k, e⟩ := le_ex _ _ g
      have e1 : h s = ze ratR _ := by rw [e]; exact hz k
      have e2 : h (s + 1) = ze ratR _ := by rw [e]; exact hz (k + 1)
      have z : ∀ v, ft B C D h (s + 1) v = ratR.zero := fun v => by
        show ratR.neg (GenLast.Rr ratR C D (h s) (h (s + 1)) v) = _
        rw [e1, e2]
        exact rr_z ratR bD bC v
      rw [z]
      exact ⟨F0, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) F0⟩

section
variable (X : Nat → H4 Q) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (uX : ∀ l, qn ratR (X l) = ratR.one)
  (p : Q) (p0 : ratO.le ratR.zero p) (fP : Fl ratR ratO X P p)
  (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x)) (N : Nat) (h : Nat → Vc Q (dm nl m)) (hz : ∀ k, h (N + 1 + k) = ze ratR _)
  (E : ∀ k j, k + j + 1 = N → E3 ratR (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2)))
  (α β : Nat → S → S) (eα : ∀ t x, Pe (ι (α t x)) (shf ratR (ι x) (rp ratR nl m iv l (h t)))) (eβ : ∀ t x, Pe (ι (β t x)) (shf ratR (ι x) (rp ratR nl m iv l (VecSol.ng ratR _ (h t)))))
  (r β' : Q) (r0 : ratO.le ratR.zero r) (β0 : ratO.le ratR.zero β') (sh : ∀ t, Sh ratR ratO nl m r (h t))
  (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b n L P Tr β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b n L P Tr (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)

/-- the last term between two points -/
def gt (t0 : Nat) (x x' : S) : Q := ft (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) h t0
  (VecSol.ad ratR _ (VecSol.ad ratR _ (ph nl m (ι x)) (VecSol.ng ratR _ (ph nl m (ι x')))) (h t0))

include a0 b0 n0 uX p0 fP hi i0 hl r0 β0 h1 h2 in
/-- **the two remainders at the points** -/
theorem two (x y : S) (hx : Nr ratR ratO nl m β' (ι x)) (hy : Nr ratR ratO nl m β' (ι y)) (x' y' : S) (δ δ' : Vc Q (dm nl m)) (hd : Sh ratR ratO nl m r δ) (hd' : Sh ratR ratO nl m r δ')
    (ex : Pe (ι x') (shf ratR (ι x) (rp ratR nl m iv l δ))) (ey : Pe (ι y') (shf ratR (ι y) (rp ratR nl m iv l δ'))) :
    ab ratR ratO (ratR.add (En ratR X a b n s t L P Tr (ι x) (ι y)) (ratR.neg (Qu ratR nl m X a b n s t L P Tr (ph nl m (ι x)) (ph nl m (ι y))))) ε ∧
    ab ratR ratO (ratR.add (En ratR X a b n s t L P Tr (ι x') (ι y')) (ratR.neg (Qu ratR nl m X a b n s t L P Tr (VecSol.ad ratR _ (ph nl m (ι x)) δ) (VecSol.ad ratR _ (ph nl m (ι y)) δ')))) ε := by
  have o1 := GaussPos.one_nn ratR ratO
  refine ⟨LinBd.ab_mo ratR ratO _ _ _ (PtVec.rem0 ratR ratO nl m X a b n s t L P Tr PolyLoss.rtQ o1 a0 b0 n0 uX p p0 fP β' β0 _ _ hx hy) h1, ?_⟩
  rw [en_cg ratR X a b n s t L P Tr _ _ _ _ ex ey]
  exact LinBd.ab_mo ratR ratO _ _ _ (PtVec.rem ratR ratO nl m X a b n s t L P Tr PolyLoss.rtQ o1 a0 b0 n0 uX p p0 fP β' (ratR.add r r) _ _ β0 (nn_add ratR ratO _ _ r0 r0) _ _ _ _ δ δ' hx hy
    (rs ratR ratO nl m iv l hi i0 hl r r0 δ hd) (rs ratR ratO nl m iv l hi i0 hl r r0 δ' hd')) h2

include a0 b0 n0 uX p0 fP hi i0 hl ui hz E eα eβ r0 β0 sh ε0 h1 h2 in
/-- **the step inequality along a classical path** -/
theorem stp (Ma M0 ε' : Q) (hM : ratO.le ratR.zero M0) (hε : ratO.le ratR.zero ε') (hε0 : ε' ≠ ratR.zero)
    (hB : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y))))) (P1 P2 : Nat → S → Prop) :
    ∃ F, ratO.le ratR.zero F ∧ (∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F) ∧
      ∃ N0, ∀ j (V1 V2 : S → S → Q) (θ ϑ : Q), ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one → (∀ x y, ratO.le ratR.zero (V2 x y)) →
        (∀ t0 x y, P1 t0 x → V1 x y = ratR.zero ∨ ((Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) ∧ V1 x y = ex (N0 + j) (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y)))))) →
        (∀ t0 x y, P2 t0 x → V1 x y = ratR.zero ∨ ((Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) ∧ V1 x y = ex (N0 + j) (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y)))))) →
        (∀ t0 x y, (Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) →
          ratO.le (ratR.mul θ (ex (N0 + j) (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι (α t0 x)) (ι (α (t0 + 1) y))))))) (V2 (α t0 x) (α (t0 + 1) y))) →
        (∀ t0 x y, (Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) →
          ratO.le (ratR.mul θ (ex (N0 + j) (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι (β t0 x)) (ι (β (t0 + 1) y))))))) (V2 (β t0 x) (β (t0 + 1) y))) →
        ReachSwap.StpP ratR ratO V1 V2 α β (fun t0 x y => ex (N0 + j) (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x y)))
          (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex (N0 + j) (four ε))) (ratR.mul ϑ ϑ)) P1 P2 N := by
  have bA := lA ratR nl m X a b n s t L P Tr
  have bC := lC ratR nl m X a b s t L P
  have bD := lD ratR nl m X a b n s t L P Tr
  obtain ⟨F, F0, hF⟩ := ft_bd nl m bA bD bC h N hz
  have f4 : ratO.le ratR.zero (four ε) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ ε0 ε0) (nn_add ratR ratO _ _ ε0 ε0)
  have F2 := nn_add ratR ratO _ _ F0 F0
  have g : ∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F := fun t0 x x' => hF t0 _ _ (ui x) (ui x')
  have hq := GenLast.ex_fin bA bD bC h N (fun t s e => E t s e) (PtVec.mu ratR nl m X a b s t L P) (PtVec.nu ratR nl m X a b s t L P)
    (PtVec.mu_ad ratR nl m X a b s t L P) (PtVec.mu_ng ratR nl m X a b s t L P) (PtVec.nu_ad ratR nl m X a b s t L P) (PtVec.nu_ng ratR nl m X a b s t L P)
    (StepPt.Ct ratR (StepRev.bs ratR X) a b s t L P) (fun x : S => ph nl m (ι x))
  refine ⟨F, F0, g, ?_⟩
  exact StepNear.stp (fun x y => Qu ratR nl m X a b n s t L P Tr (ph nl m (ι x)) (ph nl m (ι y)))
    (fun t0 x y => Qu ratR nl m X a b n s t L P Tr (VecSol.ad ratR _ (ph nl m (ι x)) (h t0)) (VecSol.ad ratR _ (ph nl m (ι y)) (h (t0 + 1))))
    (fun t0 x y => Qu ratR nl m X a b n s t L P Tr (VecSol.ad ratR _ (ph nl m (ι x)) (VecSol.ng ratR _ (h t0))) (VecSol.ad ratR _ (ph nl m (ι y)) (VecSol.ng ratR _ (h (t0 + 1)))))
    (gt nl m X a b n s t L P Tr ι h) (fun x y => En ratR X a b n s t L P Tr (ι x) (ι y)) Ma F α β N hq ε ε' (ratR.add M0 (ratR.add (ratR.add F F) (four ε))) P1 P2
    (fun _ x y => Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) (fun _ x y => Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y))
    (fun t0 x y w => two nl m X a b n s t L P Tr a0 b0 n0 uX p p0 fP iv l hi i0 hl ι r β' r0 β0 ε h1 h2 x y w.1 w.2 _ _ _ _ (sh t0) (sh (t0 + 1)) (eα t0 x) (eα (t0 + 1) y))
    (fun t0 x y w => two nl m X a b n s t L P Tr a0 b0 n0 uX p p0 fP iv l hi i0 hl ι r β' r0 β0 ε h1 h2 x y w.1 w.2 _ _ _ _ (sh_ng ratR ratO nl m r _ (sh t0)) (sh_ng ratR ratO nl m r _ (sh (t0 + 1))) (eβ t0 x) (eβ (t0 + 1) y))
    (nn_add ratR ratO _ _ hM (nn_add ratR ratO _ _ F2 f4)) hε hε0
    ⟨f4, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ hM F2) (by lib_ring)⟩
    (fun x y => ⟨(hB x y).1, ratO.le_trans _ _ _ (hB x y).2 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ F2 f4) (by lib_ring))⟩)
    (fun t0 x x' => ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (g t0 x x').2) (by lib_ring),
      of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hM f4) (to_sub ratR ratO _ _ (g t0 x x').1)) (by lib_ring)⟩)
end

end StpBox
#print axioms StpBox.up_un
#print axioms StpBox.iu
#print axioms StpBox.dbl
#print axioms StpBox.tv_hv
#print axioms StpBox.half
#print axioms StpBox.qn_tv
#print axioms StpBox.up_ok
#print axioms StpBox.up_ng
#print axioms StpBox.back
#print axioms StpBox.up_z
#print axioms StpBox.up_on
#print axioms StpBox.sh_ng
#print axioms StpBox.rs
#print axioms StpBox.en_cg
#print axioms StpBox.ln_p
#print axioms StpBox.ln_r
#print axioms StpBox.rr_z
#print axioms StpBox.le_ex
#print axioms StpBox.ft_bd
#print axioms StpBox.two
#print axioms StpBox.stp
