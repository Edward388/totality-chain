/-
  ym/StepPt — T45, CL1-b3 (Band0, region of BandP, step 47m-11o): the quadratic form of one time step as a function of the two points.
  A point u of the first time gives a part i₁ u of the coordinates on Ix (ym/StepForm), a point v of the second time a part i₂ v; the time links may belong to either.
  Bt is the form of all plaquettes with the weights a, b; Lt its linear part, Ct the constant.
    lbt      Bt is a symmetric form
    splt     **the form of ym/StepForm is Bt(ℓ, ℓ) + 2 Lt(ℓ) + Ct**
    lbi bli  A = Bt(i₁, i₁) and D = Bt(i₂, i₂) are symmetric forms and C = Bt(i₁, i₂) is biadditive, if i₁ and i₂ are linear at each index
    qs       **Bt at i₁ u + i₂ v is the step A(u, u) + 2 C(u, v) + D(v, v) of ym/GenSwap, so this step is ≥ 0**
  So the exchange of ym/GenSwap and ym/StepNear can be used for the lattice as soon as the step has no zeros in the sense of ym/GenSwap.path; this is not shown here.
  Lean 4 core only, no axioms.
-/
import ym.StepForm
import ym.StepNear

namespace StepPt

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq fq z0)
open ClassPath (Lb lb_ad)
open GenSwap (Bl q)
open FormBase (la ln ls lz lam lam_ad lam_ng lb nn)
open StepForm (Ix tq px py Ts)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a multiple of a form -/
theorem lb_mu {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X} {B : X → X → R} (a : R) (b : Lb K ad ng sc ze B) : Lb K ad ng sc ze (fun x y => K.mul a (B x y)) where
  bi := {
    sy := fun x y => by rw [b.bi.sy]
    ar := fun x y z => by
      rw [b.bi.ar]
      lib_ring
    nr := fun x y => by
      rw [b.bi.nr]
      lib_ring }
  sr := fun c x y => by
    rw [b.sr]
    lib_ring
  zr := fun x => by
    rw [b.zr]
    lib_ring

section
variable (x : Ix → H4 R) (a b : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))

/-- the form -/
def Bt (l l' : Ix → H4 R) : R :=
  K.add (K.mul a (FormBase.B K x (L.map (tq s t)) l l')) (K.mul b (K.add (FormBase.B K x (P.map px) l l') (FormBase.B K x (P.map py) l l')))
/-- the linear part -/
def Lt (l : Ix → H4 R) : R := K.add (K.mul a (lam K x (L.map (tq s t)) l)) (K.mul b (K.add (lam K x (P.map px) l) (lam K x (P.map py) l)))
/-- the constant -/
def Ct : R := Ts K a b s t L P (fun q => qn K (m1 K (plq K x q)))

theorem lbt : Lb K (la K) (ln K) (ls K) (lz K) (Bt K x a b s t L P) :=
  lb_ad (lb_mu K a (lb K x (L.map (tq s t)))) (lb_mu K b (lb_ad (lb K x (P.map px)) (lb K x (P.map py))))

theorem lt_ad (l l' : Ix → H4 R) : Lt K x a b s t L P (la K l l') = K.add (Lt K x a b s t L P l) (Lt K x a b s t L P l') := by
  unfold Lt
  rw [lam_ad, lam_ad, lam_ad]
  lib_ring
theorem lt_ng (l : Ix → H4 R) : Lt K x a b s t L P (ln K l) = K.neg (Lt K x a b s t L P l) := by
  unfold Lt
  rw [lam_ng, lam_ng, lam_ng]
  lib_ring

/-- **the form, the linear part and the constant** -/
theorem splt (l : Ix → H4 R) : Ts K a b s t L P (fq K x l) = K.add (K.add (Bt K x a b s t L P l l) (K.add (Lt K x a b s t L P l) (Lt K x a b s t L P l))) (Ct K x a b s t L P) := by
  unfold Ts Bt Lt Ct
  rw [FormBase.split, FormBase.split, FormBase.split]
  unfold Ts
  lib_ring

theorem lq_cg (l l' : Ix → H4 R) (h : ∀ i, l i = l' i) (p : Ix × Ix × Ix × Ix) : lq K x l p = lq K x l' p := by
  unfold FixBase.lq
  rw [h, h, h, h]
theorem b_cg (Q : List (Ix × Ix × Ix × Ix)) (l l' m m' : Ix → H4 R) (h : ∀ i, l i = l' i) (g : ∀ i, m i = m' i) : FormBase.B K x Q l m = FormBase.B K x Q l' m' :=
  CellLoss.sm_cg K _ _ (fun q => by rw [lq_cg K x l l' h, lq_cg K x m m' g]) Q
theorem bt_cg (l l' m m' : Ix → H4 R) (h : ∀ i, l i = l' i) (g : ∀ i, m i = m' i) : Bt K x a b s t L P l m = Bt K x a b s t L P l' m' := by
  unfold Bt
  rw [b_cg K x _ l l' m m' h g, b_cg K x _ l l' m m' h g, b_cg K x _ l l' m m' h g]
theorem lt_cg (l l' : Ix → H4 R) (h : ∀ i, l i = l' i) : Lt K x a b s t L P l = Lt K x a b s t L P l' := by
  have e : ∀ Q, lam K x Q l = lam K x Q l' := fun Q => CellLoss.sm_cg K _ _ (fun q => by rw [lq_cg K x l l' h]) Q
  unfold Lt
  rw [e, e, e]

theorem bt_nn (an : O.le K.zero a) (bn : O.le K.zero b) (l : Ix → H4 R) : O.le K.zero (Bt K x a b s t L P l l) :=
  nn_add K O _ _ (O.mul_nonneg _ _ an (nn K O x _ l)) (O.mul_nonneg _ _ bn (nn_add K O _ _ (nn K O x _ l) (nn K O x _ l)))

section
variable {X : Type} (ad : X → X → X) (ng : X → X) (sc : R → X → X) (ze : X)

/-- linear at each index -/
structure Li (i : X → Ix → H4 R) : Prop where
  a : ∀ u v j, i (ad u v) j = qa K (i u j) (i v j)
  n : ∀ u j, i (ng u) j = qg K (i u j)
  s : ∀ c u j, i (sc c u) j = FormBase.qs K c (i u j)
  z : ∀ j, i ze j = z0 K

variable {ad ng sc ze} (i1 i2 : X → Ix → H4 R) (h1 : Li K ad ng sc ze i1) (h2 : Li K ad ng sc ze i2)

include h1 h2 in
/-- **the mixed part is biadditive** -/
theorem bli : Bl K ad ng sc ze (fun u v => Bt K x a b s t L P (i1 u) (i2 v)) := by
  have B := lbt K x a b s t L P
  exact {
    al := fun u v w => (bt_cg K x a b s t L P _ (la K (i1 u) (i1 v)) _ _ (h1.a u v) (fun _ => rfl)).trans (B.bi.al _ _ _)
    ar := fun u v w => (bt_cg K x a b s t L P _ _ _ (la K (i2 v) (i2 w)) (fun _ => rfl) (h2.a v w)).trans (B.bi.ar _ _ _)
    nl := fun u v => (bt_cg K x a b s t L P _ (ln K (i1 u)) _ _ (h1.n u) (fun _ => rfl)).trans (B.bi.nl _ _)
    nr := fun u v => (bt_cg K x a b s t L P _ _ _ (ln K (i2 v)) (fun _ => rfl) (h2.n v)).trans (B.bi.nr _ _)
    sl := fun c u v => (bt_cg K x a b s t L P _ (ls K c (i1 u)) _ _ (h1.s c u) (fun _ => rfl)).trans ((B.bi.sy _ _).trans ((B.sr _ _ _).trans (by rw [B.bi.sy])))
    sr := fun c u v => (bt_cg K x a b s t L P _ _ _ (ls K c (i2 v)) (fun _ => rfl) (h2.s c v)).trans (B.sr _ _ _)
    zl := fun v => (bt_cg K x a b s t L P _ (lz K) _ _ h1.z (fun _ => rfl)).trans ((B.bi.sy _ _).trans (B.zr _))
    zr := fun u => (bt_cg K x a b s t L P _ _ _ (lz K) (fun _ => rfl) h2.z).trans (B.zr _) }

include h1 in
/-- **the part of one point is a symmetric form** -/
theorem lbi : Lb K ad ng sc ze (fun u v => Bt K x a b s t L P (i1 u) (i1 v)) := by
  have c := bli K x a b s t L P i1 i1 h1 h1
  exact { bi := { sy := fun u v => (lbt K x a b s t L P).bi.sy _ _, ar := c.ar, nr := c.nr }, sr := c.sr, zr := c.zr }

/-- **the step** -/
theorem qs (u v : X) : Bt K x a b s t L P (la K (i1 u) (i2 v)) (la K (i1 u) (i2 v)) =
    q K (fun u v => Bt K x a b s t L P (i1 u) (i1 v)) (fun u v => Bt K x a b s t L P (i1 u) (i2 v)) (fun u v => Bt K x a b s t L P (i2 u) (i2 v)) u v := by
  have B := lbt K x a b s t L P
  show _ = K.add (K.add (Bt K x a b s t L P (i1 u) (i1 u)) (K.add (Bt K x a b s t L P (i1 u) (i2 v)) (Bt K x a b s t L P (i1 u) (i2 v)))) (Bt K x a b s t L P (i2 v) (i2 v))
  rw [B.bi.ar, B.bi.al, B.bi.al, B.bi.sy (i2 v) (i1 u)]
  lib_ring

theorem q_nn (an : O.le K.zero a) (bn : O.le K.zero b) (u v : X) :
    O.le K.zero (q K (fun u v => Bt K x a b s t L P (i1 u) (i1 v)) (fun u v => Bt K x a b s t L P (i1 u) (i2 v)) (fun u v => Bt K x a b s t L P (i2 u) (i2 v)) u v) := by
  rw [← qs K x a b s t L P i1 i2 u v]
  exact bt_nn K O x a b s t L P an bn _
end
end

end StepPt
#print axioms StepPt.lb_mu
#print axioms StepPt.lbt
#print axioms StepPt.lt_ad
#print axioms StepPt.lt_ng
#print axioms StepPt.splt
#print axioms StepPt.lq_cg
#print axioms StepPt.b_cg
#print axioms StepPt.bt_cg
#print axioms StepPt.lt_cg
#print axioms StepPt.bt_nn
#print axioms StepPt.bli
#print axioms StepPt.lbi
#print axioms StepPt.qs
#print axioms StepPt.q_nn
