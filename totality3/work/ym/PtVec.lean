/-
  ym/PtVec — T45, CL1-b3 (Band0, region of BandP, step 47m-11x): the points of the lattice, their coordinates as vectors, and the remainders of a step.
  A point is a pair of configurations: the time links h and the links g of a slice, relative to the base (ym/StepRev.bs), with 1 outside the range.
    ph       the vector of the imaginary parts (ym/BoxPt)
    core     the energy of a step with the weight of the tree links is near its quadratic form, for any coordinates near the links
    form     **the quadratic form of ym/StepForm with the tree weight is the step A + 2 C + D of ym/BoxPt with a linear part and a constant**
    rem0     **the remainder at a pair of points**
    rem      **the remainder at the points shifted by group elements r, r' whose coordinates are near vectors δ, δ'**
  So the two remainders of ym/StepNear.stp have explicit bounds of third order.  The number of plaquettes and of tree links stands in them.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.BoxPt
import ym.ShiftNear

namespace PtVec

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open SU2Char (cN)
open FixBase (fq er ea z0)
open RadMom (ab ab_add)
open StepForm (Ix cfg tq px py Ts Mc ab_mu)
open StepRev (bs)
open VecSol (Vc co ze)
open BoxPt
open ShiftNear (im im_err im_nb)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## vectors from triples -/

/-- the vector of N triples -/
def pk : ∀ N, (Nat → V3 R) → Vc R (th N)
  | 0, _ => ()
  | N + 1, f => ((f 0).x, ((f 0).y, ((f 0).z, pk N (fun j => f (j + 1)))))

theorem pv_pk : ∀ N (f : Nat → V3 R) j, j < N → pv K (th N) (pk N f) j = ⟨K.zero, f j⟩
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ + 1, _, 0, _ => rfl
  | N + 1, f, j + 1, h => pv_pk N (fun j => f (j + 1)) j (Nat.lt_of_succ_lt_succ h)

/-- f on the first n numbers, then g -/
def jn : Nat → (Nat → V3 R) → (Nat → V3 R) → Nat → V3 R
  | 0, _, g, j => g j
  | _ + 1, f, _, 0 => f 0
  | n + 1, f, g, j + 1 => jn n (fun i => f (i + 1)) g j
theorem jn_l : ∀ n (f g : Nat → V3 R) j, j < n → jn n f g j = f j
  | 0, _, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ + 1, _, _, 0, _ => rfl
  | n + 1, f, g, j + 1, h => jn_l n (fun i => f (i + 1)) g j (Nat.lt_of_succ_lt_succ h)
theorem jn_r : ∀ n (f g : Nat → V3 R) j, jn n f g (n + j) = g j
  | 0, _, g, j => congrArg g (Nat.zero_add j)
  | n + 1, f, g, j => by
    rw [Nat.succ_add]
    exact jn_r n (fun i => f (i + 1)) g j

/-- a point -/
structure Pt (R : Type) where
  h : Nat → H4 R
  g : Nat → H4 R

variable (nl m : Nat)

/-- **the coordinates of a point** -/
def ph (u : Pt R) : Vc R (dm nl m) := pk (nl + m) (jn nl (fun l => (u.g l).v) (fun v => (u.h v).v))

/-- 1 outside the range -/
structure Ot (u : Pt R) : Prop where
  h : ∀ v, m ≤ v → u.h v = qo K
  g : ∀ l, nl ≤ l → u.g l = qo K

theorem im_o : im K (qo K) = z0 K := rfl

theorem xc_ph (u : Pt R) (o : Ot K nl m u) (l : Nat) : xc K nl m (ph nl m u) l = im K (u.g l) := by
  unfold xc
  cases Nat.lt_or_ge l nl with
  | inl g =>
    rw [bl_t l nl g]
    show pv K (th (nl + m)) (pk (nl + m) _) l = _
    rw [pv_pk K _ _ l (Nat.lt_of_lt_of_le g (Nat.le_add_right nl m)), jn_l nl _ _ l g]
    rfl
  | inr g =>
    have e : ∀ a b, b ≤ a → bl a b = false := fun a => by
      induction a with
      | zero =>
        intro b h
        cases b with
        | zero => rfl
        | succ b => exact absurd h (Nat.not_succ_le_zero b)
      | succ a ih =>
        intro b h
        cases b with
        | zero => rfl
        | succ b => exact ih b (Nat.le_of_succ_le_succ h)
    rw [e l nl g, o.g l g]
    rfl
theorem hc_ph (u : Pt R) (o : Ot K nl m u) (v : Nat) : hc K nl m (ph nl m u) v = im K (u.h v) := by
  unfold hc
  cases Nat.lt_or_ge v m with
  | inl g =>
    show pv K (th (nl + m)) (pk (nl + m) _) (nl + v) = _
    rw [pv_pk K _ _ _ (Nat.add_lt_add_left g nl), jn_r nl]
    rfl
  | inr g =>
    have b : dm nl m ≤ th (nl + v) := th_mo _ _ (Nat.add_le_add_left g nl)
    unfold pv
    rw [co_out K _ _ _ b, co_out K _ _ _ (Nat.le_trans b (Nat.le_add_right _ 1)), co_out K _ _ _ (Nat.le_trans b (Nat.le_add_right _ 2)), o.h v g]
    rfl

/-! ## the energy of a step -/

section
variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

/-- the squares of the tree links of both slices -/
def Tw (l : Ix → H4 R) : R := K.mul n (K.add (sm K (fun i => qn K (l (Sum.inr (Sum.inl i)))) Tr) (sm K (fun i => qn K (l (Sum.inr (Sum.inr i)))) Tr))
/-- **the energy of the links G over the base**, twice, with the weight of the tree -/
def Ee (G : Ix → H4 R) : R :=
  K.add (K.add (K.add (Mc K a b L P) (K.neg (Ts K a b s t L P (pl K (mv K (bs K X) G))))) (K.add (Mc K a b L P) (K.neg (Ts K a b s t L P (pl K (mv K (bs K X) G))))))
    (Tw K n Tr (fun i => im K (G i)))
/-- its quadratic form at the coordinates l -/
def Eq' (l : Ix → H4 R) : R := K.add (Ts K a b s t L P (fq K (bs K X) l)) (Tw K n Tr l)
/-- the error -/
def Er (β c d p : R) : R := K.add (K.mul (Mc K a b L P) (er K β c d p)) (K.mul n (K.add (K.mul (cN K Tr.length) (ea K d c)) (K.mul (cN K Tr.length) (ea K d c))))

theorem sm_e {A : Type} (f g : A → R) (e : R) (h : ∀ i, ab K O (K.add (f i) (K.neg (g i))) e) : ∀ L : List A, ab K O (K.add (sm K f L) (K.neg (sm K g L))) (K.mul (cN K L.length) e)
  | [] => by
    constructor
    · refine R2aAbs.leq K O _ _ ?_
      show K.add K.zero (K.neg K.zero) = K.mul K.zero e
      lib_ring
    · refine R2aAbs.leq K O _ _ ?_
      show K.neg (K.add K.zero (K.neg K.zero)) = K.mul K.zero e
      lib_ring
  | i :: L => by
    have x := ab_add K O _ _ _ _ (h i) (sm_e f g e h L)
    have e1 : K.add (K.add (f i) (K.neg (g i))) (K.add (sm K f L) (K.neg (sm K g L))) = K.add (K.add (f i) (sm K f L)) (K.neg (K.add (g i) (sm K g L))) := by lib_ring
    have e2 : K.add e (K.mul (cN K L.length) e) = K.mul (K.add K.one (cN K L.length)) e := by lib_ring
    rw [e1, e2] at x
    exact x

variable (rt : Rt K O) (h1 : O.le K.zero K.one) (a0 : O.le K.zero a) (b0 : O.le K.zero b) (n0 : O.le K.zero n) (uX : ∀ l, qn K (X l) = K.one)
  (p : R) (p0 : O.le K.zero p) (fP : ∀ q, q ∈ P → Nb K O (m1 K (plq K X q)) p)

include p0 uX in
/-- the time plaquettes of the base are 1 -/
theorem tim (l : Nat) : Nb K O (m1 K (plq K (bs K X) (tq s t l))) p := by
  have e : plq K (bs K X) (tq s t l) = qo K := by
    show qm K (qm K (qm K (X l) (qo K)) (qc K (X l))) (qc K (qo K)) = qo K
    have c : qc K (qo K) = qo K := by
      apply h4_ext <;> (dsimp only [qc, qo, ng]; try lib_ring)
    rw [qm_one, inv_r K _ (uX l), c, qm_one]
  rw [e]
  refine ⟨p0, ?_⟩
  have z : qn K (m1 K (qo K)) = K.zero := by
    dsimp only [qn, nr, dot, m1, qa, qg, qo, ad, ng]
    lib_ring
  rw [z]
  exact O.mul_nonneg _ _ p0 p0

include rt h1 a0 b0 n0 uX p0 fP in
/-- **the energy near its form** -/
theorem core (β c d : R) (β0 : O.le K.zero β) (G l : Ix → H4 R) (hG : ∀ i, Sm K O β (G i)) (hl : ∀ i, Nb K O (qa K (m1 K (G i)) (qg K (l i))) c) (hd : ∀ i, Nb K O (l i) d)
    (hw : ∀ i, (l i).w = K.zero) : ab K O (K.add (Ee K X a b n s t L P Tr G) (K.neg (Eq' K X a b n s t L P Tr l))) (Er K a b n L P Tr β c d p) := by
  have x := StepForm.near K O rt h1 β c d p β0 (bs K X) G l (ubs K X uX) hG hl hd a b a0 b0 s t L P (fun i _ => tim K O X s t uX p p0 i) fP fP (mv K (bs K X) G) (fun _ => rfl)
  have y : ∀ i, ab K O (K.add (qn K (im K (G i))) (K.neg (qn K (l i)))) (ea K d c) := fun i => by
    have e : Nb K O (qa K (im K (G i)) (qg K (l i))) c := by
      have w := im_nb K O c (qa K (qa K (m1 K (G i)) (qg K (l i))) (qo K)) (by
        have z : m1 K (qa K (qa K (m1 K (G i)) (qg K (l i))) (qo K)) = qa K (m1 K (G i)) (qg K (l i)) := by
          generalize qa K (m1 K (G i)) (qg K (l i)) = q
          cases q with | mk w v =>
          cases v
          apply h4_ext <;> (dsimp only [m1, qa, qg, qo, ad, ng]; lib_ring)
        rw [z]
        exact hl i)
      have z : im K (qa K (qa K (m1 K (G i)) (qg K (l i))) (qo K)) = qa K (im K (G i)) (qg K (l i)) := by
        have hwi := hw i
        generalize l i = q at hwi ⊢
        generalize G i = g
        cases q with | mk w v =>
        cases v
        cases g with | mk w' v =>
        cases v
        have hwi' : w = K.zero := hwi
        rw [hwi']
        apply h4_ext <;> (dsimp only [im, m1, qa, qg, qo, ad, ng]; lib_ring)
      rw [z] at w
      exact w
    have q := FixBase.sq K O rt (l i) (qa K (im K (G i)) (qg K (l i))) d c (hd i) e
    have z : qa K (l i) (qa K (im K (G i)) (qg K (l i))) = im K (G i) := by
      generalize l i = q
      generalize im K (G i) = g
      cases q with | mk w v =>
      cases v
      cases g with | mk w' v =>
      cases v
      apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)
    rw [z] at q
    exact q
  have y1 := sm_e K O _ _ _ (fun i : Nat => y (Sum.inr (Sum.inl i))) Tr
  have y2 := sm_e K O _ _ _ (fun i : Nat => y (Sum.inr (Sum.inr i))) Tr
  have r := ab_add K O _ _ _ _ x (ab_mu K O n _ _ n0 (ab_add K O _ _ _ _ y1 y2))
  refine Eq.mp (congrArg (fun z => ab K O z (Er K a b n L P Tr β c d p)) ?_) r
  unfold Ee Eq' Tw
  dsimp only
  generalize Ts K a b s t L P (pl K (mv K (bs K X) G)) = x1
  generalize Ts K a b s t L P (fq K (bs K X) l) = x2
  generalize Mc K a b L P = x3
  lib_ring

/-! ## the form as a function of two vectors -/

/-- the linear parts -/
def mu (u : Vc R (dm nl m)) : R := K.add (StepPt.Lt K (bs K X) a b s t L P (i1 K nl m u)) (StepPt.Lt K (bs K X) a b s t L P (i1 K nl m u))
def nu (u : Vc R (dm nl m)) : R := K.add (StepPt.Lt K (bs K X) a b s t L P (i2 K nl m u)) (StepPt.Lt K (bs K X) a b s t L P (i2 K nl m u))

theorem mu_ad (u v : Vc R (dm nl m)) : mu K nl m X a b s t L P (VecSol.ad K _ u v) = K.add (mu K nl m X a b s t L P u) (mu K nl m X a b s t L P v) := by
  unfold mu
  rw [StepPt.lt_cg K (bs K X) a b s t L P _ _ ((li1 K nl m).a u v)]
  have e := StepPt.lt_ad K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m v)
  unfold FormBase.la at e
  rw [e]
  lib_ring
theorem mu_ng (u : Vc R (dm nl m)) : mu K nl m X a b s t L P (VecSol.ng K _ u) = K.neg (mu K nl m X a b s t L P u) := by
  unfold mu
  rw [StepPt.lt_cg K (bs K X) a b s t L P _ _ ((li1 K nl m).n u)]
  have e := StepPt.lt_ng K (bs K X) a b s t L P (i1 K nl m u)
  unfold FormBase.ln at e
  rw [e]
  lib_ring
theorem nu_ad (u v : Vc R (dm nl m)) : nu K nl m X a b s t L P (VecSol.ad K _ u v) = K.add (nu K nl m X a b s t L P u) (nu K nl m X a b s t L P v) := by
  unfold nu
  rw [StepPt.lt_cg K (bs K X) a b s t L P _ _ ((li2 K nl m).a u v)]
  have e := StepPt.lt_ad K (bs K X) a b s t L P (i2 K nl m u) (i2 K nl m v)
  unfold FormBase.la at e
  rw [e]
  lib_ring
theorem nu_ng (u : Vc R (dm nl m)) : nu K nl m X a b s t L P (VecSol.ng K _ u) = K.neg (nu K nl m X a b s t L P u) := by
  unfold nu
  rw [StepPt.lt_cg K (bs K X) a b s t L P _ _ ((li2 K nl m).n u)]
  have e := StepPt.lt_ng K (bs K X) a b s t L P (i2 K nl m u)
  unfold FormBase.ln at e
  rw [e]
  lib_ring

/-- **the step as a function of two vectors** -/
def Qu (u v : Vc R (dm nl m)) : R :=
  K.add (K.add (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u v) (K.add (mu K nl m X a b s t L P u) (nu K nl m X a b s t L P v))) (StepPt.Ct K (bs K X) a b s t L P)

theorem form (u v : Vc R (dm nl m)) : Eq' K X a b n s t L P Tr (FormBase.la K (i1 K nl m u) (i2 K nl m v)) = Qu K nl m X a b n s t L P Tr u v := by
  have g : StepPt.Bt K (bs K X) a b s t L P (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) =
    K.add (K.add (StepPt.Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u)) (FormSwap.tw K (StepPt.Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v)))) (StepPt.Bt K (bs K X) a b s t L P (i2 K nl m v) (i2 K nl m v)) :=
    StepPt.qs K (bs K X) a b s t L P (i1 K nl m) (i2 K nl m) u v
  have w1 : sm K (fun i => qn K (FormBase.la K (i1 K nl m u) (i2 K nl m v) (Sum.inr (Sum.inl i)))) Tr = sm K (fun i => ip K (xc K nl m u i) (xc K nl m u i)) Tr := CellLoss.sm_cg K _ _ (fun i => by
    rw [FormBase.ip_qn]
    exact congrArg (qn K) (StepZero.qa_z K (xc K nl m u i))) Tr
  have w2 : sm K (fun i => qn K (FormBase.la K (i1 K nl m u) (i2 K nl m v) (Sum.inr (Sum.inr i)))) Tr = sm K (fun i => ip K (xc K nl m v i) (xc K nl m v i)) Tr := CellLoss.sm_cg K _ _ (fun i => by
    rw [FormBase.ip_qn]
    exact congrArg (qn K) (FixBase.z_ad K (xc K nl m v i))) Tr
  unfold Eq' Tw
  rw [w1, w2, StepPt.splt, g, StepPt.lt_ad]
  unfold Qu GenSwap.q Af Cf Df Tf mu nu FormSwap.tw
  generalize StepPt.Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u) = x1
  generalize StepPt.Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v) = x2
  generalize StepPt.Bt K (bs K X) a b s t L P (i2 K nl m v) (i2 K nl m v) = x3
  generalize StepPt.Lt K (bs K X) a b s t L P (i1 K nl m u) = x4
  generalize StepPt.Lt K (bs K X) a b s t L P (i2 K nl m v) = x5
  generalize StepPt.Ct K (bs K X) a b s t L P = x6
  lib_ring

/-- the energy of a step between two points -/
def En (u v : Pt R) : R := Ee K X a b n s t L P Tr (cfg v.h u.g v.g)

/-- every link near 1 -/
structure Nr (β : R) (u : Pt R) : Prop where
  o : Ot K nl m u
  h : ∀ v, Sm K O β (u.h v)
  g : ∀ l, Sm K O β (u.g l)

theorem pur (w1 w2 : Vc R (dm nl m)) : ∀ i, (FormBase.la K (i1 K nl m w1) (i2 K nl m w2) i).w = K.zero := by
  have z : K.add K.zero K.zero = K.zero := by lib_ring
  have x : ∀ u l, (xc K nl m u l).w = K.zero := fun u l => by
    unfold xc
    cases bl l nl with
    | true => rfl
    | false => rfl
  intro i
  match i with
  | Sum.inl v => exact z
  | Sum.inr (Sum.inl l) =>
    show K.add (xc K nl m w1 l).w K.zero = K.zero
    rw [x, z]
  | Sum.inr (Sum.inr l) =>
    show K.add K.zero (xc K nl m w2 l).w = K.zero
    rw [x, z]

include rt h1 a0 b0 n0 uX p0 fP in
/-- **the remainder at two points** -/
theorem rem0 (β : R) (β0 : O.le K.zero β) (u v : Pt R) (hu : Nr K O nl m β u) (hv : Nr K O nl m β v) :
    ab K O (K.add (En K X a b n s t L P Tr u v) (K.neg (Qu K nl m X a b n s t L P Tr (ph nl m u) (ph nl m v)))) (Er K a b n L P Tr β (K.mul β β) β p) := by
  have e : ∀ i, FormBase.la K (i1 K nl m (ph nl m u)) (i2 K nl m (ph nl m v)) i = im K (cfg v.h u.g v.g i) := fun i => match i with
    | Sum.inl w => (FixBase.z_ad K _).trans (hc_ph K nl m v hv.o w)
    | Sum.inr (Sum.inl l) => (StepZero.qa_z K _).trans (xc_ph K nl m u hu.o l)
    | Sum.inr (Sum.inr l) => (FixBase.z_ad K _).trans (xc_ph K nl m v hv.o l)
  have G : ∀ i, Sm K O β (cfg v.h u.g v.g i) := fun i => match i with
    | Sum.inl w => hv.h w
    | Sum.inr (Sum.inl l) => hu.g l
    | Sum.inr (Sum.inr l) => hv.g l
  rw [← form]
  exact core K O X a b n s t L P Tr rt h1 a0 b0 n0 uX p p0 fP β (K.mul β β) β β0 _ _ G (fun i => by
    rw [e i]
    exact im_err K O rt h1 β _ (G i)) (fun i => by
    rw [e i]
    exact im_nb K O β _ (G i).nb) (pur K nl m _ _)

/-- the shift of a point by group elements -/
def shf (u r : Pt R) : Pt R := ⟨fun v => qm K (u.h v) (r.h v), fun l => qm K (u.g l) (r.g l)⟩

/-- r is near the vector δ -/
structure Rs (β' c' d' : R) (r : Pt R) (δ : Vc R (dm nl m)) : Prop where
  h : ∀ v, Sm K O β' (r.h v) ∧ Nb K O (qa K (m1 K (r.h v)) (qg K (hc K nl m δ v))) c' ∧ Nb K O (hc K nl m δ v) d'
  g : ∀ l, Sm K O β' (r.g l) ∧ Nb K O (qa K (m1 K (r.g l)) (qg K (xc K nl m δ l))) c' ∧ Nb K O (xc K nl m δ l) d'

include rt h1 a0 b0 n0 uX p0 fP in
/-- **the remainder at two shifted points** -/
theorem rem (β β' c' d' : R) (β0 : O.le K.zero β) (β0' : O.le K.zero β') (u v r r' : Pt R) (δ δ' : Vc R (dm nl m)) (hu : Nr K O nl m β u) (hv : Nr K O nl m β v)
    (hr : Rs K O nl m β' c' d' r δ) (hr' : Rs K O nl m β' c' d' r' δ') :
    ab K O (K.add (En K X a b n s t L P Tr (shf K u r) (shf K v r')) (K.neg (Qu K nl m X a b n s t L P Tr (VecSol.ad K _ (ph nl m u) δ) (VecSol.ad K _ (ph nl m v) δ'))))
      (Er K a b n L P Tr (K.add β β') (K.add (K.add (K.mul β β) c') (K.mul β β')) (K.add β d') p) := by
  have one : ∀ (q r ρ : H4 R), Sm K O β q → (Sm K O β' r ∧ Nb K O (qa K (m1 K r) (qg K ρ)) c' ∧ Nb K O ρ d') →
      Sm K O (K.add β β') (qm K q r) ∧ Nb K O (qa K (m1 K (qm K q r)) (qg K (qa K (im K q) ρ))) (K.add (K.add (K.mul β β) c') (K.mul β β')) ∧ Nb K O (qa K (im K q) ρ) (K.add β d') := fun q r ρ hq h =>
    ⟨ShiftNear.sm_pr K O rt h1 β β' q r hq h.1, ShiftNear.pr K O rt β β' (K.mul β β) c' q r (im K q) ρ hq.nb h.1.nb (im_err K O rt h1 β q hq) h.2.1, nb_add K O rt _ _ _ _ (im_nb K O β q hq.nb) h.2.2⟩
  have T : ∀ i, Sm K O (K.add β β') (cfg (shf K v r').h (shf K u r).g (shf K v r').g i) ∧
      Nb K O (qa K (m1 K (cfg (shf K v r').h (shf K u r).g (shf K v r').g i)) (qg K (FormBase.la K (i1 K nl m (VecSol.ad K _ (ph nl m u) δ)) (i2 K nl m (VecSol.ad K _ (ph nl m v) δ')) i))) (K.add (K.add (K.mul β β) c') (K.mul β β')) ∧
      Nb K O (FormBase.la K (i1 K nl m (VecSol.ad K _ (ph nl m u) δ)) (i2 K nl m (VecSol.ad K _ (ph nl m v) δ')) i) (K.add β d') := fun i => by
    match i with
    | Sum.inl w =>
      have e : FormBase.la K (i1 K nl m (VecSol.ad K _ (ph nl m u) δ)) (i2 K nl m (VecSol.ad K _ (ph nl m v) δ')) (Sum.inl w) = qa K (im K (v.h w)) (hc K nl m δ' w) :=
        (FixBase.z_ad K _).trans ((pv_ad K _ _ _ _).trans (congrArg (fun q => qa K q (hc K nl m δ' w)) (hc_ph K nl m v hv.o w)))
      rw [e]
      exact one _ _ _ (hv.h w) (hr'.h w)
    | Sum.inr (Sum.inl l) =>
      have e : FormBase.la K (i1 K nl m (VecSol.ad K _ (ph nl m u) δ)) (i2 K nl m (VecSol.ad K _ (ph nl m v) δ')) (Sum.inr (Sum.inl l)) = qa K (im K (u.g l)) (xc K nl m δ l) :=
        (StepZero.qa_z K _).trans ((xc_ad K nl m _ _ l).trans (congrArg (fun q => qa K q (xc K nl m δ l)) (xc_ph K nl m u hu.o l)))
      rw [e]
      exact one _ _ _ (hu.g l) (hr.g l)
    | Sum.inr (Sum.inr l) =>
      have e : FormBase.la K (i1 K nl m (VecSol.ad K _ (ph nl m u) δ)) (i2 K nl m (VecSol.ad K _ (ph nl m v) δ')) (Sum.inr (Sum.inr l)) = qa K (im K (v.g l)) (xc K nl m δ' l) :=
        (FixBase.z_ad K _).trans ((xc_ad K nl m _ _ l).trans (congrArg (fun q => qa K q (xc K nl m δ' l)) (xc_ph K nl m v hv.o l)))
      rw [e]
      exact one _ _ _ (hv.g l) (hr'.g l)
  rw [← form]
  exact core K O X a b n s t L P Tr rt h1 a0 b0 n0 uX p p0 fP (K.add β β') _ (K.add β d') (nn_add K O _ _ β0 β0') _ _ (fun i => (T i).1) (fun i => (T i).2.1) (fun i => (T i).2.2) (pur K nl m _ _)
end

end PtVec
#print axioms PtVec.pv_pk
#print axioms PtVec.jn_l
#print axioms PtVec.jn_r
#print axioms PtVec.im_o
#print axioms PtVec.xc_ph
#print axioms PtVec.hc_ph
#print axioms PtVec.sm_e
#print axioms PtVec.tim
#print axioms PtVec.core
#print axioms PtVec.mu_ad
#print axioms PtVec.mu_ng
#print axioms PtVec.nu_ad
#print axioms PtVec.nu_ng
#print axioms PtVec.form
#print axioms PtVec.pur
#print axioms PtVec.rem0
#print axioms PtVec.rem
