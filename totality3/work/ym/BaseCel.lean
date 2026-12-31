/-
  ym/BaseCel — T45, CL1-b3 (Band0, region of BandP, step 47m-12w): the bases of the cells of the box.
  A cell is a list of points whose slices are within c₁ of each other.  The exchange over a cell needs a base with tree links 1 and small plaquettes near the cell.
  Such a base is made from one point of the cell which is not cut.
    Bs       the slice with its tree links replaced by 1, and it is within σ of the slice (bs_n)
    pq_mv    a plaquette moves by at most 4 σ if its links move by at most σ
    gt       a test for one slice: the tree links and the plaquettes have small energy; a step which is kept passes it (ct_g)
    base     **a cell is cut at all its points, or has a base with tree links 1 and plaquettes within p₁ + 4 σ of 1, and all its points are within c₁ + σ of the base**
  So any cover by small cells can be used, and the number of the cells is that of a cover of the slices.  Lean 4 core only, no axioms.
-/
import ym.OwBox

namespace BaseCel

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open PlaqMove (Nb)
open CurlMove (m1 plq)
open SliceGp (Cf vl vl_un)
open EnBase (Cp E0 mk)
open GaugeNear (di)
open ShiftNear (im)
open KerPt (tl)
open LocKern (al al_t al_i)
open StepCut (te te_1 te_2 ct kc)
open StpBox (Fl)
open OwBox (Nx)

/-- f with the first m values replaced by 1 -/
def tf : Nat → (Nat → H4 Q) → Nat → H4 Q
  | 0, f, i => f i
  | _ + 1, _, 0 => qo ratR
  | m + 1, f, i + 1 => tf m (fun j => f (j + 1)) i
theorem tf_l : ∀ m f i, i < m → tf m f i = qo ratR
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | m + 1, f, i + 1, h => tf_l m (fun j => f (j + 1)) i (Nat.lt_of_succ_lt_succ h)
theorem tf_r : ∀ m f i, m ≤ i → tf m f i = f i
  | 0, _, _, _ => rfl
  | m + 1, _, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, f, i + 1, h => tf_r m (fun j => f (j + 1)) i (Nat.le_of_succ_le_succ h)
theorem un_o : qn ratR (qo ratR) = ratR.one := rfl
theorem tf_u (m : Nat) (f : Nat → H4 Q) (h : ∀ i, qn ratR (f i) = ratR.one) (i : Nat) : qn ratR (tf m f i) = ratR.one := by
  cases Nat.lt_or_ge i m with
  | inl g =>
    rw [tf_l m f i g]
    exact un_o
  | inr g =>
    rw [tf_r m f i g]
    exact h i

variable (nl m : Nat)

/-- **the slice with the tree links 1** -/
def Bs (x : Cf ratR nl) : Cf ratR nl := mk nl (tf m (vl ratR nl x)) (tf_u m _ (vl_un ratR nl x))

theorem bs_o (hm : m ≤ nl) (x : Cf ratR nl) (i : Nat) (h : i ∈ tl m (fun i => i)) : vl ratR nl (Bs nl m x) i = qo ratR := by
  obtain ⟨j, hj, e⟩ := KerPt.tl_mem m (fun i => i) i h
  have e' : i = j := e
  rw [e']
  exact (EnBase.vl_mk nl _ _ j (Nat.lt_of_lt_of_le hj hm)).trans (tf_l m _ j hj)

/-- **the distance of the base** -/
theorem bs_n (x : Cf ratR nl) (σ : Q) (σ0 : ratO.le ratR.zero σ) (h : ∀ i, i < m → Nb ratR ratO (di ratR (vl ratR nl x i) (qo ratR)) σ) (i : Nat) :
    Nb ratR ratO (di ratR (vl ratR nl x i) (vl ratR nl (Bs nl m x) i)) σ := by
  cases Nat.lt_or_ge i nl with
  | inl g =>
    rw [show vl ratR nl (Bs nl m x) i = tf m (vl ratR nl x) i from EnBase.vl_mk nl _ _ i g]
    cases Nat.lt_or_ge i m with
    | inl k =>
      rw [tf_l m _ i k]
      exact h i k
    | inr k =>
      rw [tf_r m _ i k]
      exact GaugeNear.di_0 ratR ratO _ _ σ0
  | inr g =>
    rw [EnBase.vl_out nl x i g, EnBase.vl_out nl (Bs nl m x) i g]
    exact GaugeNear.di_0 ratR ratO _ _ σ0

/-- two products -/
theorem mv2 (a b a' b' : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b' = ratR.one) (r r' : Q) (h : Nb ratR ratO (di ratR a a') r) (h' : Nb ratR ratO (di ratR b b') r') :
    Nb ratR ratO (di ratR (qm ratR a b) (qm ratR a' b')) (ratR.add r' r) :=
  NearStep.tri ratR ratO PolyLoss.rtQ _ (qm ratR a b') _ _ _ (NearStep.nb_e ratR ratO (NearStep.di_l ratR a b b' ha) h') (NearStep.nb_e ratR ratO (NearStep.di_r ratR b' a a' hb) h)

theorem di_cc (a b : H4 Q) : qn ratR (di ratR (qc ratR a) (qc ratR b)) = qn ratR (di ratR a b) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  dsimp only [di, SheetSum.qa, SheetSum.qg, qn, qc, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  lib_ring

/-- **a plaquette with moved links** -/
theorem pq_mv (X Y : Nat → H4 Q) (uX : ∀ i, qn ratR (X i) = ratR.one) (uY : ∀ i, qn ratR (Y i) = ratR.one) (σ : Q) (h : ∀ i, Nb ratR ratO (di ratR (X i) (Y i)) σ) (p : Q) (q : Nat × Nat × Nat × Nat)
    (hp : Nb ratR ratO (m1 ratR (plq ratR X q)) p) : Nb ratR ratO (m1 ratR (plq ratR Y q)) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p) := by
  have uc : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  have a1 := mv2 _ _ _ _ (uX q.1) (uY q.2.1) σ σ (h q.1) (h q.2.1)
  have a2 := mv2 _ _ _ _ (um _ _ (uX q.1) (uX q.2.1)) (uc _ (uY q.2.2.1)) _ σ a1 (NearStep.nb_e ratR ratO (di_cc _ _) (h q.2.2.1))
  have a3 := mv2 _ _ _ _ (um _ _ (um _ _ (uX q.1) (uX q.2.1)) (uc _ (uX q.2.2.1))) (uc _ (uY q.2.2.2)) _ σ a2 (NearStep.nb_e ratR ratO (di_cc _ _) (h q.2.2.2))
  exact NearStep.tri ratR ratO PolyLoss.rtQ _ _ (qo ratR) _ _ (NearStep.nb_e ratR ratO (NearStep.di_s ratR _ _) a3) hp

variable (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D : Q)

/-- all members of a list pass a test -/
def aL {A : Type} (f : A → Bool) : List A → Bool
  | [] => true
  | x :: l => match f x with
    | true => aL f l
    | false => false
theorem aL_t {A : Type} (f : A → Bool) : ∀ l, aL f l = true → ∀ x, x ∈ l → f x = true
  | y :: l, h, x, hx => by
    unfold aL at h
    cases e : f y with
    | false =>
      rw [e] at h
      exact Bool.noConfusion h
    | true =>
      rw [e] at h
      cases hx with
      | head => exact e
      | tail _ g => exact aL_t f l h x g
theorem aL_i {A : Type} (f : A → Bool) : ∀ l, (∀ x, x ∈ l → f x = true) → aL f l = true
  | [], _ => rfl
  | y :: l, h => by
    unfold aL
    rw [h y (List.Mem.head _)]
    exact aL_i f l (fun x hx => h x (List.Mem.tail _ hx))

/-- **the test for one slice** -/
def gt (x : Cf ratR nl) : Bool :=
  match al (fun i => te ratR.zero (vl ratR nl x i).w) m with
  | true => match al (fun i => te (ratR.mul n (qn ratR (im ratR (vl ratR nl x i)))) D) m with
    | true => aL (fun q => te (ratR.mul b (qn ratR (m1 ratR (plq ratR (vl ratR nl x) q)))) D) P
    | false => false
  | false => false

theorem gt_t (x : Cf ratR nl) (h : gt nl m b n P D x = true) : (∀ i, i < m → ratO.le ratR.zero (vl ratR nl x i).w) ∧ (∀ i, i < m → ratO.le (ratR.mul n (qn ratR (im ratR (vl ratR nl x i)))) D) ∧
    ∀ q, q ∈ P → ratO.le (ratR.mul b (qn ratR (m1 ratR (plq ratR (vl ratR nl x) q)))) D := by
  unfold gt at h
  cases e : al (fun i => te ratR.zero (vl ratR nl x i).w) m with
  | false =>
    rw [e] at h
    exact Bool.noConfusion h
  | true =>
    rw [e] at h
    cases e' : al (fun i => te (ratR.mul n (qn ratR (im ratR (vl ratR nl x i)))) D) m with
    | false =>
      rw [e'] at h
      exact Bool.noConfusion h
    | true =>
      rw [e'] at h
      exact ⟨fun i hi => te_1 _ _ (al_t _ m e i hi), fun i hi => te_1 _ _ (al_t _ m e' i hi), fun q hq => te_1 _ _ (aL_t _ P h q hq)⟩

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n)
include a0 b0 n0 in
/-- **the first point of a step which is kept passes the test** -/
theorem ct_g (x y : Cp nl m) (h : ct nl m a b n s t L P D x y = true) : gt nl m b n P D x.2 = true := by
  obtain ⟨hE, wx, _⟩ := StepCut.ct_t nl m a b n s t L P D x y h
  have g1 := al_i (fun i => te ratR.zero (vl ratR nl x.2 i).w) m (fun i hi => te_2 _ _ (wx i hi))
  have g2 := al_i (fun i => te (ratR.mul n (qn ratR (im ratR (vl ratR nl x.2 i)))) D) m (fun i hi => te_2 _ _ (by
    refine ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ (NearStep.en_n nl m a b n s t L P (tl m (fun i => i)) a0 b0 n0 x y i (KerPt.mem_tl m (fun i => i) i hi)) hE)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ n0 (PlaqQuad.qn0 ratR ratO (im ratR (vl ratR nl y.2 i)))) ?_
    generalize qn ratR (im ratR (vl ratR nl y.2 i)) = u
    generalize qn ratR (im ratR (vl ratR nl x.2 i)) = v
    lib_ring))
  have g3 := aL_i (fun q => te (ratR.mul b (qn ratR (m1 ratR (plq ratR (vl ratR nl x.2) q)))) D) P (fun q hq => te_2 _ _ (by
    refine ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ (NearStep.en_b nl m a b n s t L P (tl m (fun i => i)) a0 b0 n0 x y q hq) hE)
    have uc : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
    have um := RectStokes.un_mul ratR
    have ux := vl_un ratR nl x.2
    have e : qn ratR (m1 ratR (plq ratR (vl ratR nl x.2) q)) = NearStep.df nl m x y (StepForm.px q) :=
      CurlMove.qn_m1 ratR _ (um _ _ (um _ _ (um _ _ (ux q.1) (ux q.2.1)) (uc _ (ux q.2.2.1))) (uc _ (ux q.2.2.2)))
    rw [e]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ b0 (NearStep.df_nn nl m x y (StepForm.py q))) ?_
    generalize NearStep.df nl m x y (StepForm.py q) = u
    generalize NearStep.df nl m x y (StepForm.px q) = v
    lib_ring))
  unfold gt
  rw [g1, g2]
  exact g3

/-- one member passes or none does -/
theorem some {A : Type} (f : A → Bool) : ∀ c : List A, (∀ y, y ∈ c → f y = false) ∨ ∃ y, y ∈ c ∧ f y = true
  | [] => Or.inl (fun _ h => nomatch h)
  | x :: c => by
    cases e : f x with
    | true => exact Or.inr ⟨x, List.Mem.head _, e⟩
    | false =>
      cases some f c with
      | inl g =>
        refine Or.inl (fun y hy => ?_)
        cases hy with
        | head => exact e
        | tail _ h => exact g y h
      | inr g =>
        obtain ⟨y, hy, h⟩ := g
        exact Or.inr ⟨y, List.Mem.tail _ hy, h⟩

include a0 b0 n0 in
/-- **the base of a cell** -/
theorem base (bn : b ≠ ratR.zero) (nn : n ≠ ratR.zero) (hm : m ≤ nl) (σ p1 c1 : Q) (σ0 : ratO.le ratR.zero σ) (p0 : ratO.le ratR.zero p1) (hσ : ratO.le (ratR.add D D) (ratR.mul n (ratR.mul σ σ))) (hp : ratO.le D (ratR.mul b (ratR.mul p1 p1)))
    (F : Cp nl m → Cp nl m → Q) (c : List (Cp nl m)) (hc : ∀ y, y ∈ c → ∀ y', y' ∈ c → Nx nl y'.2 c1 y.2) :
    (∀ y, y ∈ c → ∀ z, kc nl m a b n s t L P D F y z = ratR.zero) ∨
      ∃ B : Cf ratR nl, (∀ i, i ∈ tl m (fun i => i) → vl ratR nl B i = qo ratR) ∧ Fl ratR ratO (vl ratR nl B) P (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) ∧ ∀ y, y ∈ c → Nx nl B (ratR.add c1 σ) y.2 := by
  cases some (fun y : Cp nl m => gt nl m b n P D y.2) c with
  | inl g =>
    refine Or.inl (fun y hy z => ?_)
    cases StepCut.kc_c nl m a b n s t L P D F y z with
    | inl e => exact e
    | inr e =>
      have k := g y hy
      have k' := ct_g nl m a b n s t L P D a0 b0 n0 y z e.1
      rw [k'] at k
      exact Bool.noConfusion k
  | inr g =>
    obtain ⟨y0, h0, g⟩ := g
    obtain ⟨g1, g2, g3⟩ := gt_t nl m b n P D y0.2 g
    have tr : ∀ i, i < m → Nb ratR ratO (di ratR (vl ratR nl y0.2 i) (qo ratR)) σ := fun i hi => StepCut.tr_b _ (vl_un ratR nl y0.2 i) (g1 i hi) n D σ n0 nn σ0 (g2 i hi) hσ
    have nb := bs_n nl m y0.2 σ σ0 tr
    refine Or.inr ⟨Bs nl m y0.2, bs_o nl m hm y0.2, fun q hq => ?_, fun y hy i hi => ?_⟩
    · exact pq_mv _ _ (vl_un ratR nl y0.2) (vl_un ratR nl (Bs nl m y0.2)) σ nb p1 q ⟨p0, StepCut.canc _ _ b b0 bn (ratO.le_trans _ _ _ (g3 q hq) hp)⟩
    · exact NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ (hc y hy y0 h0 i hi) (nb i)

end BaseCel
#print axioms BaseCel.tf_l
#print axioms BaseCel.tf_r
#print axioms BaseCel.un_o
#print axioms BaseCel.tf_u
#print axioms BaseCel.bs_o
#print axioms BaseCel.bs_n
#print axioms BaseCel.mv2
#print axioms BaseCel.di_cc
#print axioms BaseCel.pq_mv
#print axioms BaseCel.aL_t
#print axioms BaseCel.aL_i
#print axioms BaseCel.gt_t
#print axioms BaseCel.ct_g
#print axioms BaseCel.some
#print axioms BaseCel.base
