/-
  ym/FlatCel — T45, CL1-b3 (Band0, region of BandP, step 47m-13f): a cover of the slices of the box by small cells, whose number has an exponent which does not depend on the box.
  A slice which fails the test of ym/BaseCel gets the number 0.  The other slices get the number of their three closing links (ym/GridKey).
  In a slice which passes the test all links are determined by the three closing links up to a small distance (ym/FibFlat), so slices with the same number are close.
    small    small plaquettes on the list of the slice give the hypothesis of ym/FibFlat
    pair     two families with tree links 1, small plaquettes and close closing links are close at every link
    near     the same for two slices which pass the test and have the same number
    cover    **every cell is cut at all its points, or has a base as in ym/BaseCel; there are (2 N + 1)^12 + 1 cells** (num)
  The side of the box enters only through the distances (Nf q and the number of the plaquettes).  Lean 4 core only, no axioms.
-/
import ym.GridKey
import ym.FibFlat

namespace FlatCel

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open PlaqMove (Nb)
open CurlMove (m1 plq)
open SliceGp (Cf vl vl_un)
open EnBase (Cp)
open GaugeNear (di)
open SU2Char (cN)
open GaussSum (sm)
open BoxKer (cu)
open SliceTree (nu un dz Pb)
open FibFlat (Nf bk bv co)
open StepCut (kc)
open StpBox (Fl)
open OwBox (Nx)
open BaseCel (gt Bs)
open GridKey (key code sz)

/-- the total defect -/
theorem tot (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (r : Q) : ∀ P : List (Nat × Nat × Nat × Nat), (∀ q, q ∈ P → ratO.le (qn ratR (m1 ratR (plq ratR u q))) r) →
    ratO.le (ratR.add (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (FlatStep.pl ratR u) P))) (ratR.add (cN ratR P.length) (ratR.neg (sm ratR (FlatStep.pl ratR u) P)))) (ratR.mul (cN ratR P.length) r)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.add ratR.zero (ratR.neg ratR.zero)) = ratR.mul ratR.zero r
    lib_ring)
  | q :: P, h => by
    have um := RectStokes.un_mul ratR
    have uc : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
    have a := h q (List.Mem.head _)
    have e : qn ratR (m1 ratR (plq ratR u q)) = ratR.add (ratR.add ratR.one (ratR.neg (plq ratR u q).w)) (ratR.add ratR.one (ratR.neg (plq ratR u q).w)) :=
      CurlMove.qn_m1 ratR _ (um _ _ (um _ _ (um _ _ (hu q.1) (hu q.2.1)) (uc _ (hu q.2.2.1))) (uc _ (hu q.2.2.2)))
    rw [e] at a
    have b := tot u hu r P (fun q hq => h q (List.Mem.tail _ hq))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR P.length)) r) (ratR.neg (ratR.add (ratR.add (ratR.add ratR.one (cN ratR P.length)) (ratR.neg (ratR.add (plq ratR u q).w (sm ratR (FlatStep.pl ratR u) P))))
      (ratR.add (ratR.add ratR.one (cN ratR P.length)) (ratR.neg (ratR.add (plq ratR u q).w (sm ratR (FlatStep.pl ratR u) P)))))) = _
    generalize (plq ratR u q).w = x
    generalize sm ratR (FlatStep.pl ratR u) P = y
    generalize cN ratR P.length = z
    lib_ring

theorem df_di (a b : H4 Q) (hb : qn ratR b = ratR.one) : SheetSum.df ratR (qm ratR a (qc ratR b)) = qn ratR (di ratR a b) := by
  have e : ∀ q : H4 Q, SheetSum.df ratR q = qn ratR (di ratR q (qo ratR)) := fun q => by
    cases q with | mk x v =>
    cases v
    dsimp only [SheetSum.df, SheetSum.dl, di, SheetSum.qa, SheetSum.qg, qo, qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  rw [e, ← RectStokes.inv_r ratR b hb]
  exact NearStep.di_r ratR (qc ratR b) a b ((RectStokes.qn_qc ratR b).trans hb)

theorem bv_o (q : Nat) (x : Nat → H4 Q) (z : BoxKer.Tr) (μ : Nat) (h : co z μ ≠ q) : bv q x z μ = qo ratR := by
  unfold bv
  cases Nat.decEq (co z μ) q with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl
theorem bv_un (q : Nat) (x : Nat → H4 Q) (h : ∀ i, qn ratR (x i) = ratR.one) (z : BoxKer.Tr) (μ : Nat) : qn ratR (bv q x z μ) = ratR.one := by
  cases Nat.decEq (co z μ) q with
  | isTrue e =>
    rw [FibFlat.bv_t q x z μ e]
    exact h μ
  | isFalse e =>
    rw [bv_o q x z μ e]
    exact BaseCel.un_o
theorem bv_nb (q : Nat) (x y : Nat → H4 Q) (δ : Q) (δ0 : ratO.le ratR.zero δ) (h : ∀ i, i < 3 → Nb ratR ratO (di ratR (x i) (y i)) δ) (z : BoxKer.Tr) (μ : Nat) (hμ : μ < 3) :
    Nb ratR ratO (di ratR (bv q x z μ) (bv q y z μ)) δ := by
  cases Nat.decEq (co z μ) q with
  | isTrue e =>
    rw [FibFlat.bv_t q x z μ e, FibFlat.bv_t q y z μ e]
    exact h μ hμ
  | isFalse e =>
    rw [bv_o q x z μ e, bv_o q y z μ e]
    exact GaugeNear.di_0 ratR ratO _ _ δ0

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (s j r : Q) (s0 : ratO.le ratR.zero s) (j0 : ratO.le ratR.zero j) (jn : ratR.add j j ≠ ratR.zero)
  (hj : ratR.mul j s = ratR.one) (hs : ratO.le (ratR.mul (cN ratR (Pb (cu (q + 1)) m).length) r) s) (η : Q) (η0 : ratO.le ratR.zero η)
  (hη : ratO.le (ratR.mul (cN ratR (Nf q * Nf q)) s) (ratR.mul η η))

include hV s0 j0 jn hj hs in
theorem small (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hP : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (qn ratR (m1 ratR (plq ratR u p))) r) :
    TorusComb.Sm ratR ratO s (SliceTorus.Us (q + 1) m u) := by
  have T := ratO.le_trans _ _ _ (tot u hu r _ hP) hs
  refine SliceTorus.small0 (q + 1) m u hu hV (ratR.add j j) s (nn_add ratR ratO _ _ j0 j0) jn s0 0 (R2aAbs.leq ratR ratO _ _ ?_) ?_
  · show ratR.add (ratR.add ratR.one ratR.zero) (ratR.add ratR.one ratR.zero) = ratR.mul (ratR.add j j) s
    rw [show ratR.mul (ratR.add j j) s = ratR.add (ratR.mul j s) (ratR.mul j s) by lib_ring, hj]
    lib_ring
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ j0 (to_sub ratR ratO _ _ T)) ?_
    generalize ratR.add (cN ratR (Pb (cu (q + 1)) m).length) (ratR.neg (sm ratR (FlatStep.pl ratR u) (Pb (cu (q + 1)) m))) = x
    show ratR.add (ratR.add ratR.one ratR.zero) (ratR.neg (ratR.mul (ratR.add j j) x)) = _
    rw [← hj]
    lib_ring

include hV s0 j0 jn hj hs η0 hη in
/-- one family and the values of its closing links -/
theorem one (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hT : ∀ i, i < m → u i = qo ratR) (hP : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (qn ratR (m1 ratR (plq ratR u p))) r) (k : Nat) (hk : k < m + m + 3 + m) :
    Nb ratR ratO (di ratR (u k) (bk q m (fun μ => u (m + μ)) k)) η := by
  have ub : qn ratR (bk q m (fun μ => u (m + μ)) k) = ratR.one := by
    unfold bk
    exact bv_un q _ (fun μ => hu (m + μ)) _ _
  have f := FibFlat.flat_df q m u hu hV hT s (small q m hV s j r s0 j0 jn hj hs u hu hP) s0 k hk
  rw [df_di _ _ ub] at f
  exact ⟨η0, ratO.le_trans _ _ _ f hη⟩

include hV s0 j0 jn hj hs η0 hη in
/-- **two families** -/
theorem pair (u u' : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hu' : ∀ i, qn ratR (u' i) = ratR.one) (hT : ∀ i, i < m → u i = qo ratR) (hT' : ∀ i, i < m → u' i = qo ratR)
    (hP : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (qn ratR (m1 ratR (plq ratR u p))) r) (hP' : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (qn ratR (m1 ratR (plq ratR u' p))) r)
    (δ : Q) (δ0 : ratO.le ratR.zero δ) (h : ∀ μ, μ < 3 → Nb ratR ratO (di ratR (u (m + μ)) (u' (m + μ))) δ) (k : Nat) (hk : k < m + m + 3 + m) :
    Nb ratR ratO (di ratR (u k) (u' k)) (ratR.add η (ratR.add δ η)) := by
  have a := one q m hV s j r s0 j0 jn hj hs η η0 hη u hu hT hP k hk
  have b := one q m hV s j r s0 j0 jn hj hs η η0 hη u' hu' hT' hP' k hk
  have c : Nb ratR ratO (di ratR (bk q m (fun μ => u (m + μ)) k) (bk q m (fun μ => u' (m + μ)) k)) δ := by
    have h3 := (NuCode.nu_un (cu (q + 1)) m hV k hk).2.1
    unfold bk
    exact bv_nb q _ _ δ δ0 h _ _ h3
  exact NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ a (NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ c (NearStep.nb_e ratR ratO (NearStep.di_s ratR _ _) b))

/-! ## the cells -/

variable (a b n : Q) (sI tI : Nat → Nat) (L : List Nat) (D : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (bn : b ≠ ratR.zero) (nn : n ≠ ratR.zero)
  (σ p1 : Q) (σ0 : ratO.le ratR.zero σ) (p0 : ratO.le ratR.zero p1) (hσ : ratO.le (ratR.add D D) (ratR.mul n (ratR.mul σ σ))) (hp : ratO.le D (ratR.mul b (ratR.mul p1 p1)))
  (hr : ratO.le (ratR.mul (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1)) r)
  (N : Nat) (N0 : ratR.mul (cN ratR N) (cN ratR N) ≠ ratR.zero) (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) (ratR.mul δ δ)))

/-- the number of the three closing links -/
def ky (x : Cf ratR (m + m + 3 + m)) : Nat := code (sz (N + N + 1) 4) (fun μ => key N (vl ratR (m + m + 3 + m) x (m + μ))) 3

include hV s0 j0 jn hj hs η0 hη b0 n0 bn nn σ0 p0 hσ hp hr N0 δ0 hδ in
/-- **two slices with the same number** -/
theorem near (x y : Cf ratR (m + m + 3 + m)) (hx : gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D x = true) (hy : gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y = true) (h : ky m N x = ky m N y) :
    Nx (m + m + 3 + m) y (ratR.add σ (ratR.add (ratR.add η (ratR.add δ η)) σ)) x := by
  have hm : m ≤ m + m + 3 + m := Nat.le_add_left _ _
  have go : ∀ z : Cf ratR (m + m + 3 + m), gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D z = true → (∀ i, Nb ratR ratO (di ratR (vl ratR (m + m + 3 + m) z i) (vl ratR (m + m + 3 + m) (Bs (m + m + 3 + m) m z) i)) σ) ∧
      ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (qn ratR (m1 ratR (plq ratR (vl ratR (m + m + 3 + m) (Bs (m + m + 3 + m) m z)) p))) r := fun z hz => by
    obtain ⟨g1, g2, g3⟩ := BaseCel.gt_t (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D z hz
    have nb := BaseCel.bs_n (m + m + 3 + m) m z σ σ0 (fun i hi => StepCut.tr_b _ (vl_un ratR (m + m + 3 + m) z i) (g1 i hi) n D σ n0 nn σ0 (g2 i hi) hσ)
    refine ⟨nb, fun p hq => ratO.le_trans _ _ _ (BaseCel.pq_mv _ _ (vl_un ratR (m + m + 3 + m) z) (vl_un ratR (m + m + 3 + m) (Bs (m + m + 3 + m) m z)) σ nb p1 p ?_).2 hr⟩
    exact ⟨p0, StepCut.canc _ _ b b0 bn (ratO.le_trans _ _ _ (g3 p hq) hp)⟩
  have cl : ∀ z : Cf ratR (m + m + 3 + m), ∀ μ, μ < 3 → vl ratR (m + m + 3 + m) (Bs (m + m + 3 + m) m z) (m + μ) = vl ratR (m + m + 3 + m) z (m + μ) := fun z μ hμ =>
    (EnBase.vl_mk (m + m + 3 + m) _ _ (m + μ) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hμ m) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right m m) 3) (Nat.le_add_right _ _)))).trans (BaseCel.tf_r m _ (m + μ) (Nat.le_add_right _ _))
  have e := GridKey.code_inj _ _ _ 3 (fun μ _ => GridKey.key_lt N (vl ratR (m + m + 3 + m) x (m + μ))) (fun μ _ => GridKey.key_lt N (vl ratR (m + m + 3 + m) y (m + μ))) h
  intro k hk
  have P := pair q m hV s j r s0 j0 jn hj hs η η0 hη _ _ (vl_un ratR (m + m + 3 + m) (Bs (m + m + 3 + m) m x)) (vl_un ratR (m + m + 3 + m) (Bs (m + m + 3 + m) m y))
    (fun i hi => BaseCel.bs_o (m + m + 3 + m) m hm x i (KerPt.mem_tl m (fun i => i) i hi)) (fun i hi => BaseCel.bs_o (m + m + 3 + m) m hm y i (KerPt.mem_tl m (fun i => i) i hi)) (go x hx).2 (go y hy).2 δ δ0
    (fun μ hμ => by
      rw [cl x μ hμ, cl y μ hμ]
      exact GridKey.near N _ _ (vl_un ratR _ x _) (vl_un ratR _ y _) δ δ0 N0 hδ (e μ hμ)) k hk
  exact NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ ((go x hx).1 k) (NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ P (NearStep.nb_e ratR ratO (NearStep.di_s ratR _ _) ((go y hy).1 k)))

/-- the number of the cell of a point -/
def kp (y : Cp (m + m + 3 + m) m) : Nat := match gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y.2 with
  | true => ky m N y.2 + 1
  | false => 0

theorem kp_lt (y : Cp (m + m + 3 + m) m) : kp q m b n D N y < sz (sz (N + N + 1) 4) 3 + 1 := by
  unfold kp
  cases gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y.2 with
  | true => exact Nat.succ_lt_succ (GridKey.code_lt _ _ 3 (fun μ _ => GridKey.key_lt N _))
  | false => exact Nat.succ_pos _

theorem kp_0 (y : Cp (m + m + 3 + m) m) (h : kp q m b n D N y = 0) : gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y.2 = false := by
  unfold kp at h
  cases e : gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y.2 with
  | true =>
    rw [e] at h
    exact Nat.noConfusion h
  | false => rfl
theorem kp_1 (y : Cp (m + m + 3 + m) m) (k : Nat) (h : kp q m b n D N y = k + 1) : gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y.2 = true ∧ ky m N y.2 = k := by
  unfold kp at h
  cases e : gt (m + m + 3 + m) m b n (Pb (cu (q + 1)) m) D y.2 with
  | true =>
    rw [e] at h
    exact ⟨rfl, Nat.succ.inj h⟩
  | false =>
    rw [e] at h
    exact Nat.noConfusion h

/-- **the cells** -/
def Cs (l : List (Cp (m + m + 3 + m) m)) : List (List (Cp (m + m + 3 + m) m)) := CellSort.cs (kp q m b n D N) l (sz (sz (N + N + 1) 4) 3 + 1)

theorem sums (l : List (Cp (m + m + 3 + m) m)) (f : Cp (m + m + 3 + m) m → Q) : sm ratR f (BoxModes.li (fun c => c) (Cs q m b n D N l)) = sm ratR f l :=
  CellSort.sort ratR _ l _ (fun y _ => kp_lt q m b n D N y) f

/-- **the number of the cells** -/
theorem num (l : List (Cp (m + m + 3 + m) m)) : (Cs q m b n D N l).length = sz (sz (N + N + 1) 4) 3 + 1 := CellSort.len _ l _

include hV s0 j0 jn hj hs η0 hη a0 b0 n0 bn nn σ0 p0 hσ hp hr N0 δ0 hδ in
/-- **every cell is cut or has a base** -/
theorem cover (F : Cp (m + m + 3 + m) m → Cp (m + m + 3 + m) m → Q) (l c : List (Cp (m + m + 3 + m) m)) (hc : c ∈ Cs q m b n D N l) :
    (∀ y, y ∈ c → ∀ z, kc (m + m + 3 + m) m a b n sI tI L (Pb (cu (q + 1)) m) D F y z = ratR.zero) ∨
      ∃ B : Cf ratR (m + m + 3 + m), (∀ i, i ∈ KerPt.tl m (fun i => i) → vl ratR (m + m + 3 + m) B i = qo ratR) ∧
        Fl ratR ratO (vl ratR (m + m + 3 + m) B) (Pb (cu (q + 1)) m) (ratR.add (ratR.add σ (ratR.add σ (ratR.add σ σ))) p1) ∧
        ∀ y, y ∈ c → Nx (m + m + 3 + m) B (ratR.add (ratR.add σ (ratR.add (ratR.add η (ratR.add δ η)) σ)) σ) y.2 := by
  obtain ⟨k, _, e⟩ := CellSort.mem_cs _ l _ c hc
  have v : ∀ y, y ∈ c → kp q m b n D N y = k := fun y hy => by
    rw [e] at hy
    exact CellSort.mem_ce _ k l y hy
  cases k with
  | zero =>
    refine Or.inl (fun y hy z => ?_)
    have g := kp_0 q m b n D N y (v y hy)
    cases StepCut.kc_c (m + m + 3 + m) m a b n sI tI L (Pb (cu (q + 1)) m) D F y z with
    | inl e => exact e
    | inr e =>
      have k' := BaseCel.ct_g (m + m + 3 + m) m a b n sI tI L (Pb (cu (q + 1)) m) D a0 b0 n0 y z e.1
      rw [k'] at g
      exact Bool.noConfusion g
  | succ k =>
    refine BaseCel.base (m + m + 3 + m) m a b n sI tI L (Pb (cu (q + 1)) m) D a0 b0 n0 bn nn (Nat.le_add_left _ _) σ p1 _ σ0 p0 hσ hp F c (fun y hy y' hy' => ?_)
    obtain ⟨g, h⟩ := kp_1 q m b n D N y k (v y hy)
    obtain ⟨g', h'⟩ := kp_1 q m b n D N y' k (v y' hy')
    exact near q m hV s j r s0 j0 jn hj hs η η0 hη b n D b0 n0 bn nn σ p1 σ0 p0 hσ hp hr N N0 δ δ0 hδ y.2 y'.2 g g' (h.trans h'.symm)
end

end FlatCel
#print axioms FlatCel.tot
#print axioms FlatCel.df_di
#print axioms FlatCel.small
#print axioms FlatCel.one
#print axioms FlatCel.pair
#print axioms FlatCel.near
#print axioms FlatCel.kp_lt
#print axioms FlatCel.kp_0
#print axioms FlatCel.kp_1
#print axioms FlatCel.sums
#print axioms FlatCel.num
#print axioms FlatCel.cover
#print axioms FlatCel.bv_un
#print axioms FlatCel.bv_nb
#print axioms FlatCel.bv_o
