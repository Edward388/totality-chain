/-
  ym/GaugeNear — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d4, part 1): in the tree gauge the gauge
  transformations which matter are near a constant rotation.
  The kernel of a slice is an average over a gauge transformation h of one of the two configurations.  The m tree links are 1 in both, so the
  time plaquette of the tree link i from s_i = i to t_i > i is h_i h_{t_i}*.
    link      2 (1 − re) of this plaquette is |h_i − h_{t_i}|², exactly
    chain     **if every tree link has |h_i − h_{t_i}| ≤ r, then |h_i − h_m| ≤ k r for m ≤ i + k**
    split     h_i = k_i h_m with |k_i − 1| ≤ k r: a constant rotation and a small transformation
    slice     **if the time part of the action of two configurations of the chart is at most r², this holds for h, for all holonomies**
    box       **slice for the tree and the links of the cube, without a hypothesis about the lists**
  The number k = m − i is a crude bound of the length of the path to the
  root.  The weight of the other transformations is not estimated here.
  Over every ordered commutative ring with Rt; slice and box over the rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TimeQuad
import ym.BaseNear

namespace GaugeNear

section
open YMChain QBinom UVRec TwistGap SheetSum RectStokes PlaqMove PathShift
open CurlMove (m1)
open SU2Char (cN)
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the difference -/
def di (a b : H4 R) : H4 R := qa K a (qg K b)

/-- **the time plaquette of a tree link** -/
theorem link (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) :
    K.add (K.add K.one (K.neg (StepCost.S K (qo K) (qm K (qm K a (qo K)) (qc K b))))) (K.add K.one (K.neg (StepCost.S K (qo K) (qm K (qm K a (qo K)) (qc K b))))) = qn K (di K a b) := by
  have e : StepCost.S K (qo K) (qm K (qm K a (qo K)) (qc K b)) = StepCost.S K a b := by
    rw [qm_one]
    cases a with | mk a0 v =>
    cases v
    cases b with | mk b0 u =>
    cases u
    dsimp only [StepCost.S, qm, qc, qo, dot, ng]
    lib_ring
  rw [e]
  exact (TimeQuad.qn_sb K a b ha hb).symm

theorem di_0 (a : H4 R) (c : R) (c0 : O.le K.zero c) : Nb K O (di K a a) c := by
  refine ⟨c0, of_cert K O _ _ _ (O.mul_nonneg _ _ c0 c0) ?_⟩
  cases a with | mk a0 v =>
  cases v
  dsimp only [di, qn, qa, qg, nr, dot, ad, ng]
  lib_ring

theorem di_tr (a b c : H4 R) : qa K (di K a b) (di K b c) = di K a c := by
  apply h4_ext <;>
  · cases a with | mk a0 v =>
    cases v
    cases b with | mk b0 u =>
    cases u
    cases c with | mk c0 t =>
    cases t
    dsimp only [di, qa, qg, ad, ng]
    lib_ring

section
variable (rt : Rt K O) (h1 : O.le K.zero K.one) (m : Nat) (t : Nat → Nat) (ht : ∀ i, i < m → i < t i ∧ t i ≤ m) (h : Nat → H4 R) (r : R) (r0 : O.le K.zero r)
  (hr : ∀ i, i < m → Nb K O (di K (h i) (h (t i))) r)

include rt h1 ht r0 hr in
/-- **the path to the root** -/
theorem chain : ∀ k i, i ≤ m → m ≤ i + k → Nb K O (di K (h i) (h m)) (K.mul (cN K k) r)
  | 0, i, hi, hk => by
    have e : i = m := Nat.le_antisymm hi hk
    subst e
    exact di_0 K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 0) r0)
  | k + 1, i, hi, hk => by
    cases Nat.lt_or_ge i m with
    | inr g =>
      have e : i = m := Nat.le_antisymm hi g
      subst e
      exact di_0 K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (k + 1)) r0)
    | inl g =>
      obtain ⟨a, b⟩ := ht i g
      have w : m ≤ t i + k := Nat.le_trans hk (Nat.le_trans (Nat.le_of_eq (Nat.succ_add i k).symm) (Nat.add_le_add_right a k))
      have c := nb_add K O rt _ _ _ _ (hr i g) (chain k (t i) b w)
      rw [di_tr] at c
      have e : K.add r (K.mul (cN K k) r) = K.mul (cN K (k + 1)) r := by
        show _ = K.mul (K.add K.one (cN K k)) r
        generalize cN K k = n
        lib_ring
      rw [e] at c
      exact c
end

/-- the size of a difference is the size of the quotient -/
theorem di_m1 (a b : H4 R) (hb : qn K b = K.one) : qn K (m1 K (qm K a (qc K b))) = qn K (di K a b) := by
  have e : qm K (m1 K (qm K a (qc K b))) b = di K a b := by
    have e1 : qm K (m1 K (qm K a (qc K b))) b = qa K (qm K (qm K a (qc K b)) b) (qg K b) := by
      generalize qm K a (qc K b) = z
      apply h4_ext <;>
      · cases z with | mk z0 v =>
        cases v
        cases b with | mk b0 u =>
        cases u
        dsimp only [m1, qa, qg, qo, qm, dot, cr, sc, ad, ng]
        lib_ring
    rw [e1, qm_assoc, inv_l K b hb, qm_one]
    rfl
  have n := congrArg (qn K) e
  rw [SheetSum.qn_mul, hb] at n
  rw [← n]
  lib_ring

/-- **a constant rotation and a small transformation** -/
theorem split (a b : H4 R) (c : R) (ha : qn K a = K.one) (hb : qn K b = K.one) (h : Nb K O (di K a b) c) :
    CurlMove.Sm K O c (qm K a (qc K b)) ∧ qm K (qm K a (qc K b)) b = a := by
  refine ⟨⟨un_mul K _ _ ha (by rw [qn_qc]; exact hb), h.1, ?_⟩, by rw [qm_assoc, inv_l K b hb, qm_one]⟩
  rw [di_m1 K a b hb]
  exact h.2
end

/-! ## the slice -/

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open SliceGp (Cf Un vl vl_un)
open SheetSum (qo)
open TwistGap (qn qm qc)
open KerChart (emb)
open SliceTree (sL tL dz un td)
open PlaqMove (Nb)
open SU2Char (cN)

/-- the tree links -/
theorem tr_lt (L : BoxKer.Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (i : Nat) (hi : i < m) : sL L m i = i ∧ i < tL L m i := by
  constructor
  · unfold SliceTree.sL
    rw [SliceTree.un_lo L m i hi]
  · obtain ⟨a, b⟩ := SliceTree.dz_in L m hV i (Nat.lt_succ_of_lt hi)
    have g := SliceTree.td_gt L m hV (dz L i) a (fun e => Nat.lt_irrefl m (by rw [b] at e; rw [e] at hi; exact hi))
    unfold SliceTree.tL
    rw [SliceTree.un_lo L m i hi]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq b.symm) g

/-- twice the time part of the action, for a gauge transformation h -/
def T2 (q m v : Nat) (s t : Nat → Nat) (L : List Nat) (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR v) : Q :=
  GaussSum.sm ratR (fun l => ratR.add (ratR.add ratR.one (ratR.neg (StepCost.S ratR (vl ratR (m + m + 3 + m) (emb q m z) l) (vl ratR (m + m + 3 + m) (GaugeAct.ga v (m + m + 3 + m) s t h (emb q m z')) l))))
    (ratR.add ratR.one (ratR.neg (StepCost.S ratR (vl ratR (m + m + 3 + m) (emb q m z) l) (vl ratR (m + m + 3 + m) (GaugeAct.ga v (m + m + 3 + m) s t h (emb q m z')) l))))) L

/-- **small time part: the gauge transformation is near a constant** -/
theorem slice (q m v : Nat) (s t : Nat → Nat) (hs : ∀ i, i < m → s i = i) (ht : ∀ i, i < m → i < t i ∧ t i ≤ m) (L : List Nat) (hL : ∀ i, i < m → i ∈ L)
    (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR v) (r : Q) (r0 : ratO.le ratR.zero r) (hE : ratO.le (T2 q m v s t L z z' h) (ratR.mul r r)) (k i : Nat) (hi : i ≤ m) (hk : m ≤ i + k) :
    CurlMove.Sm ratR ratO (ratR.mul (cN ratR k) r) (qm ratR (vl ratR v h i) (qc ratR (vl ratR v h m))) ∧
      qm ratR (qm ratR (vl ratR v h i) (qc ratR (vl ratR v h m))) (vl ratR v h m) = vl ratR v h i := by
  have nn : ∀ l, ratO.le ratR.zero (ratR.add (ratR.add ratR.one (ratR.neg (StepCost.S ratR (vl ratR (m + m + 3 + m) (emb q m z) l) (vl ratR (m + m + 3 + m) (GaugeAct.ga v (m + m + 3 + m) s t h (emb q m z')) l))))
      (ratR.add ratR.one (ratR.neg (StepCost.S ratR (vl ratR (m + m + 3 + m) (emb q m z) l) (vl ratR (m + m + 3 + m) (GaugeAct.ga v (m + m + 3 + m) s t h (emb q m z')) l))))) := fun l => by
    rw [← TimeQuad.qn_sb ratR _ _ (vl_un ratR _ _ _) (vl_un ratR _ _ _)]
    exact PlaqQuad.qn0 ratR ratO _
  have hr : ∀ j, j < m → Nb ratR ratO (di ratR (vl ratR v h j) (vl ratR v h (t j))) r := fun j hj => by
    refine ⟨r0, ?_⟩
    have a := ratO.le_trans _ _ _ (BaseNear.mem_le _ nn L j (hL j hj)) hE
    have lt : j < m + m + 3 + m := Nat.lt_of_lt_of_le hj (Nat.le_add_left _ _)
    rw [GaugeAct.vl_ga v (m + m + 3 + m) s t h (emb q m z') j lt, ChartQuad.em_1 q m z j hj, ChartQuad.em_1 q m z' j hj, hs j hj,
      link ratR _ _ (vl_un ratR _ _ _) (vl_un ratR _ _ _)] at a
    exact a
  exact split ratR ratO _ _ _ (vl_un ratR _ _ _) (vl_un ratR _ _ _)
    (chain ratR ratO PolyLoss.rtQ one_nn m t ht (vl ratR v h) r r0 hr k i hi hk)

open BoxKer (In up3 up3_in)

/-- **the tree of the cube** -/
theorem box (q m : Nat) (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (z z' : Cf ratR 3 × Cf ratR (m + m)) (h : Cf ratR (m + 1)) (r : Q)
    (r0 : ratO.le ratR.zero r) (hE : ratO.le (T2 q m (m + 1) (sL (BoxKer.cu (q + 1)) m) (tL (BoxKer.cu (q + 1)) m) (SliceTree.Lb (BoxKer.cu (q + 1)) m) z z' h) (ratR.mul r r))
    (k i : Nat) (hi : i ≤ m) (hk : m ≤ i + k) :
    CurlMove.Sm ratR ratO (ratR.mul (cN ratR k) r) (qm ratR (vl ratR (m + 1) h i) (qc ratR (vl ratR (m + 1) h m))) ∧
      qm ratR (qm ratR (vl ratR (m + 1) h i) (qc ratR (vl ratR (m + 1) h m))) (vl ratR (m + 1) h m) = vl ratR (m + 1) h i := by
  refine slice q m (m + 1) _ _ (fun i hi => (tr_lt _ m hV i hi).1) (fun i hi => ⟨(tr_lt _ m hV i hi).2, ?_⟩) _ (fun i hi => ?_) z z' h r r0 hE k i hi hk
  · have a := (SliceTree.dz_in (BoxKer.cu (q + 1)) m hV i (Nat.lt_succ_of_lt hi)).1
    unfold SliceTree.tL
    rw [SliceTree.un_lo _ m i hi]
    exact Nat.le_of_lt_succ (SliceTree.si_m _ m hV _ (up3_in _ _ a _))
  · obtain ⟨a, b, e⟩ := NuCode.nu_un (BoxKer.cu (q + 1)) m hV i (Nat.lt_of_lt_of_le hi (Nat.le_add_left _ _))
    have w : SliceTree.nu (BoxKer.cu (q + 1)) m (dz (BoxKer.cu (q + 1)) (un (BoxKer.cu (q + 1)) m i).1) (un (BoxKer.cu (q + 1)) m i).2 ∈ SliceTree.Lb (BoxKer.cu (q + 1)) m :=
      SliceTorus.fm_of _ (dz (BoxKer.cu (q + 1)) (un (BoxKer.cu (q + 1)) m i).1) _ (SliceTorus.fm_of _ (un (BoxKer.cu (q + 1)) m i).2 _ (List.Mem.head _) _ (SliceTorus.rg_of _ _ b)) _ (SliceTorus.sts_of _ _ a)
    exact Eq.mp (congrArg (fun j => j ∈ SliceTree.Lb (BoxKer.cu (q + 1)) m) e) w
end

end GaugeNear
#print axioms GaugeNear.link
#print axioms GaugeNear.di_0
#print axioms GaugeNear.di_tr
#print axioms GaugeNear.chain
#print axioms GaugeNear.di_m1
#print axioms GaugeNear.split
#print axioms GaugeNear.tr_lt
#print axioms GaugeNear.slice
#print axioms GaugeNear.box
