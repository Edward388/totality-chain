/-
  ym/ExchUni — T45, CL1-b3 (Band0, region of BandP, step 47m-12b): the step inequality with constants which do not depend on the path or on the points.
  In ym/StpBox.stp the bound F of the last term and the order N₀ of the truncation were chosen after the classical path.  The points of the sums (a finite list which
  integrates exactly) are chosen after the order of the truncation, so F and N₀ must come first.
    bi_bd    **a bilinear form has one bound on all pairs of vectors with coordinates between −1 and 1**
    co1      a point with links of size ≤ 1 has such coordinates
    gt_bd    so the last term has one bound for all paths of such vectors and all points of unit quaternions
    stpN     ym/StepNear.stp at one order of the truncation
    stpU     **the step inequality on the lattice for any F and any order K_t chosen before the base, the path, the shifts, the kernels and the time**
  Lean 4 core only, no axioms.
-/
import ym.StpBox
import ym.PathSize

namespace ExchUni

open YMChain UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open QBinom hiding sumN
open PsdSos (sumN)
open RadMom (ab ab_add ab_nn)
open VecSol (Vc Ln co ze)
open SU2Char (cN)
open BoxPt (th dm hc xc pv)

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- coordinates between −1 and 1 -/
def S1 (d : Nat) (u : Vc R d) : Prop := ∀ i, ab K O (co K d u i) K.one

theorem th_al (Z : R → Prop) (f : Nat → R) : ∀ N, (∀ j, j < N → Z (f (th j)) ∧ Z (f (th j + 1)) ∧ Z (f (th j + 2))) → ∀ i, i < th N → Z (f i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    have l := h N (Nat.lt_succ_self N)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => rw [e]; exact l.2.2
    | inr g =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with
      | inl e => rw [e]; exact l.2.1
      | inr g' =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g') with
        | inl e => rw [e]; exact l.1
        | inr g'' => exact th_al Z f N (fun j hj => h j (Nat.lt_succ_of_lt hj)) i g''

theorem z1 (o1 : O.le K.zero K.one) : ab K O K.zero K.one := ⟨o1, O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) o1⟩

/-- the entries of a small quaternion -/
theorem ent (rt : Rt K O) (o1 : O.le K.zero K.one) (q : H4 R) (c : R) (h : Nb K O q c) (c1 : O.le c K.one) : ab K O q.v.x K.one ∧ ab K O q.v.y K.one ∧ ab K O q.v.z K.one := by
  have s := TwistGap.sq0 K O
  have e := h.2
  have b : ∀ a r, O.le K.zero r → K.add (K.mul a a) r = qn K q → ab K O a K.one := fun a r r0 e' => by
    have l : O.le (K.mul a a) (K.mul c c) := by
      refine O.le_trans _ _ _ ?_ e
      rw [← e']
      exact of_cert K O _ _ _ r0 (by lib_ring)
    exact LinBd.ab_mo K O _ _ _ ⟨rt _ _ h.1 l, rt _ _ h.1 (by
      rw [show K.mul (K.neg a) (K.neg a) = K.mul a a by lib_ring]
      exact l)⟩ c1
  cases q with | mk w v =>
  cases v with | mk x y z =>
  exact ⟨b x (K.add (K.add (K.mul w w) (K.mul y y)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s y)) (s z)) (by
      dsimp only [qn, nr, dot]
      lib_ring),
    b y (K.add (K.add (K.mul w w) (K.mul x x)) (K.mul z z)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s x)) (s z)) (by
      dsimp only [qn, nr, dot]
      lib_ring),
    b z (K.add (K.add (K.mul w w) (K.mul x x)) (K.mul y y)) (nn_add K O _ _ (nn_add K O _ _ (s w) (s x)) (s y)) (by
      dsimp only [qn, nr, dot]
      lib_ring)⟩

/-- **the coordinates of small links** -/
theorem co1 (rt : Rt K O) (o1 : O.le K.zero K.one) (nl m : Nat) (u : Vc R (dm nl m)) (c : R) (c1 : O.le c K.one) (h1 : ∀ i, Nb K O (xc K nl m u i) c) (h2 : ∀ v, Nb K O (hc K nl m u v) c) : S1 K O (dm nl m) u := by
  intro i
  cases Nat.lt_or_ge i (dm nl m) with
  | inr g =>
    rw [BoxPt.co_out K _ u i g]
    exact z1 K O o1
  | inl g =>
    refine th_al (fun z => ab K O z K.one) (co K (dm nl m) u) (nl + m) (fun j hj => ?_) i g
    have p : Nb K O (pv K (dm nl m) u j) c := by
      cases Nat.lt_or_ge j nl with
      | inl a =>
        have r := h1 j
        unfold xc at r
        rw [BoxPt.bl_t j nl a] at r
        exact r
      | inr a =>
        obtain ⟨k, e⟩ := StpBox.le_ex nl j a
        rw [e]
        exact h2 k
    exact ent K O rt o1 _ c p c1

theorem s1_ng (d : Nat) (u : Vc R d) (h : S1 K O d u) : S1 K O d (VecSol.ng K d u) := fun i => by
  rw [BoxPt.co_ng]
  exact LinBd.ab_ng K O _ _ (h i)

/-! ## bilinear forms -/

theorem su' (b : R) : ∀ (n : Nat) (c y : Nat → R), (∀ i, ab K O (c i) K.one) → (∀ i, i < n → ab K O (y i) b) → ab K O (sumN K (fun i => K.mul (c i) (y i)) n) (K.mul (cN K n) (K.add b b))
  | 0, _, _, _, _ => by
    constructor
    · refine R2aAbs.leq K O _ _ ?_
      show K.zero = K.mul K.zero (K.add b b)
      lib_ring
    · refine R2aAbs.leq K O _ _ ?_
      show K.neg K.zero = K.mul K.zero (K.add b b)
      lib_ring
  | n + 1, c, y, hc, hy => by
    have i := ab_add K O _ _ _ _ (LinBd.ab_m1 K O _ _ _ (hc 0) (hy 0 (Nat.succ_pos n))) (su' b n (fun i => c (i + 1)) (fun i => y (i + 1)) (fun i => hc (i + 1)) (fun i hi => hy (i + 1) (Nat.succ_lt_succ hi)))
    have e : K.mul (cN K (n + 1)) (K.add b b) = K.add (K.add b b) (K.mul (cN K n) (K.add b b)) := by
      show K.mul (K.add K.one (cN K n)) (K.add b b) = _
      lib_ring
    rw [e]
    exact i

theorem cn0 (o1 : O.le K.zero K.one) : ∀ n, O.le K.zero (cN K n)
  | 0 => O.le_refl _
  | n + 1 => nn_add K O _ _ o1 (cn0 o1 n)

/-- **one bound for a bilinear form** -/
theorem bi_bd (o1 : O.le K.zero K.one) (d : Nat) (B : Vc R d → Vc R d → R) (l1 : ∀ u, Ln K d (B u)) (l2 : ∀ v, Ln K d (fun u => B u v)) :
    ∃ M, O.le K.zero M ∧ ∀ u v, S1 K O d u → S1 K O d v → ab K O (B u v) M := by
  obtain ⟨b, b0, hb⟩ := LinBd.fam K O (fun i b => ∀ u, S1 K O d u → ab K O (B u (VecSol.E K d i)) b) (fun i b c g l u hu => LinBd.ab_mo K O _ _ _ (g u hu) l) (fun i => LinBd.li K O d _ (l2 (VecSol.E K d i))) d
  refine ⟨K.mul (cN K d) (K.add b b), O.mul_nonneg _ _ (cn0 K O o1 d) (nn_add K O _ _ b0 b0), fun u v hu hv => ?_⟩
  rw [VecSol.lin K d (B u) (l1 u) v]
  exact su' K O b d _ _ hv (fun i hi => hb i hi u hu)
end

section
open FormSwap (tw)
open ClassPath (Lb)
open GenSwap (Bl)
open GenLast (Pp Rr)
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T3 (M : R) : R := K.add (K.add M M) M
theorem t3_nn (M : R) (h : O.le K.zero M) : O.le K.zero (T3 K M) := nn_add K O _ _ (nn_add K O _ _ h h) h
theorem tw_ab (x b : R) (h : ab K O x b) : ab K O (tw K x) (tw K b) := ab_add K O _ _ _ _ h h

variable {d : Nat} {B C D : Vc R d → Vc R d → R} (bB : Lb K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) B)
  (bD : Lb K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) D) (bC : Bl K (VecSol.ad K d) (VecSol.ng K d) (VecSol.sc K d) (ze K d) C)

include bB in
theorem lb_ln (u : Vc R d) : Ln K d (B u) := ⟨fun x y => bB.bi.ar u x y, fun c x => bB.sr c u x, bB.zr u⟩
include bB in
theorem lb_ln' (v : Vc R d) : Ln K d (fun u => B u v) := ⟨fun x y => bB.bi.al x y v, fun c x => by
  rw [bB.bi.sy, bB.sr, bB.bi.sy v x], by
  rw [bB.bi.sy]
  exact bB.zr v⟩

include bB bD bC in
/-- **one bound for the linear parts** -/
theorem pr_bd (o1 : O.le K.zero K.one) : ∃ F, O.le K.zero F ∧ ∀ i k x y z, S1 K O d i → S1 K O d k → S1 K O d x → S1 K O d y → S1 K O d z →
    ab K O (Pp K B C i k (VecSol.ad K d (VecSol.ad K d x y) z)) F ∧ ab K O (Rr K C D i k (VecSol.ad K d (VecSol.ad K d x y) z)) F := by
  obtain ⟨M1, p1, h1⟩ := bi_bd K O o1 d B (lb_ln K bB) (lb_ln' K bB)
  obtain ⟨M2, p2, h2⟩ := bi_bd K O o1 d C (fun u => ⟨fun x y => bC.ar u x y, fun c x => bC.sr c u x, bC.zr u⟩) (fun v => ⟨fun x y => bC.al x y v, fun c x => bC.sl c x v, bC.zl v⟩)
  obtain ⟨M3, p3, h3⟩ := bi_bd K O o1 d D (lb_ln K bD) (lb_ln' K bD)
  have q1 := t3_nn K O M1 p1
  have q2 := t3_nn K O M2 p2
  have q3 := t3_nn K O M3 p3
  have r1 : O.le K.zero (tw K (K.add (T3 K M1) (T3 K M2))) := nn_add K O _ _ (nn_add K O _ _ q1 q2) (nn_add K O _ _ q1 q2)
  have r2 : O.le K.zero (tw K (K.add (T3 K M2) (T3 K M3))) := nn_add K O _ _ (nn_add K O _ _ q2 q3) (nn_add K O _ _ q2 q3)
  refine ⟨K.add (tw K (K.add (T3 K M1) (T3 K M2))) (tw K (K.add (T3 K M2) (T3 K M3))), nn_add K O _ _ r1 r2, fun i k x y z hi hk hx hy hz => ⟨?_, ?_⟩⟩
  · have a : ab K O (B i (VecSol.ad K d (VecSol.ad K d x y) z)) (T3 K M1) := by
      rw [bB.bi.ar, bB.bi.ar]
      exact ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (h1 _ _ hi hx) (h1 _ _ hi hy)) (h1 _ _ hi hz)
    have b : ab K O (C (VecSol.ad K d (VecSol.ad K d x y) z) k) (T3 K M2) := by
      rw [bC.al, bC.al]
      exact ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (h2 _ _ hx hk) (h2 _ _ hy hk)) (h2 _ _ hz hk)
    exact LinBd.ab_mo K O _ _ _ (tw_ab K O _ _ (ab_add K O _ _ _ _ a b)) (of_cert K O _ _ _ r2 (by lib_ring))
  · have a : ab K O (C i (VecSol.ad K d (VecSol.ad K d x y) z)) (T3 K M2) := by
      rw [bC.ar, bC.ar]
      exact ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (h2 _ _ hi hx) (h2 _ _ hi hy)) (h2 _ _ hi hz)
    have b : ab K O (D k (VecSol.ad K d (VecSol.ad K d x y) z)) (T3 K M3) := by
      rw [bD.bi.ar, bD.bi.ar]
      exact ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (h3 _ _ hk hx) (h3 _ _ hk hy)) (h3 _ _ hk hz)
    exact LinBd.ab_mo K O _ _ _ (tw_ab K O _ _ (ab_add K O _ _ _ _ a b)) (of_cert K O _ _ _ r1 (by lib_ring))
end

end ExchUni

namespace ExchUni

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn)
open QuadSwap (sb)
open NearQuad (four)
open RadMom (ab ab_nn)
open ExpSwap (Bd three)
open ExpGain (ex ex_nn)
open StepNear (Exn)

/-! ## the step inequality at one order -/

/-- the product of three truncated exponentials against four at the order N -/
def Th (M ε : Q) (N : Nat) : Prop := ∀ a1 a2 a3 k b1 b2 b3, Bd M a1 → Bd M a2 → Bd M a3 → Bd M k → Bd M b1 → Bd M b2 → Bd M b3 →
  ratO.le (ratR.add (ratR.add a1 a2) a3) (ratR.add k (ratR.add b1 (ratR.add b2 b3))) →
  ratO.le (ratR.mul (ratR.mul (ex N a1) (ex N a2)) (ex N a3)) (ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (ratR.mul (ex N k) (ratR.mul (ex N b1) (ratR.mul (ex N b2) (ex N b3)))))

section
variable {A : Type} (q : A → A → Q) (qa qb : Nat → A → A → Q) (f : Nat → A → A → Q) (b : A → A → Q) (Ma F : Q) (α β : Nat → A → A)

theorem stpN (T : Nat) (hq : Exn q qa qb f T)
    (ε ε' M : Q) (P P' : Nat → A → Prop) (S1 S2 : Nat → A → A → Prop)
    (n1 : ∀ t x y, S1 t x y → ab ratR ratO (sb ratR (b x y) (q x y)) ε ∧ ab ratR ratO (sb ratR (b (α t x) (α (t + 1) y)) (qa t x y)) ε)
    (n2 : ∀ t x y, S2 t x y → ab ratR ratO (sb ratR (b x y) (q x y)) ε ∧ ab ratR ratO (sb ratR (b (β t x) (β (t + 1) y)) (qb t x y)) ε)
    (hε : ratO.le ratR.zero ε') (hk : Bd M (four ε))
    (hB : ∀ x y, Bd M (ratR.add Ma (ratR.neg (b x y)))) (hF : ∀ t x x', Bd M (ratR.add F (f t x x'))) (N : Nat) (h3 : Th M ε' N)
    (V1 V2 : A → A → Q) (θ ϑ : Q) (θ0 : ratO.le ratR.zero θ) (ϑ0 : ratO.le ratR.zero ϑ) (hθ : ratR.mul ϑ θ = ratR.one) (V20 : ∀ x y, ratO.le ratR.zero (V2 x y))
    (hV1 : ∀ t x y, P t x → V1 x y = ratR.zero ∨ (S1 t x y ∧ V1 x y = ex N (ratR.add Ma (ratR.neg (b x y)))))
    (hV1' : ∀ t x y, P' t x → V1 x y = ratR.zero ∨ (S2 t x y ∧ V1 x y = ex N (ratR.add Ma (ratR.neg (b x y)))))
    (hV2 : ∀ t x y, S1 t x y → ratO.le (ratR.mul θ (ex N (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))))) (V2 (α t x) (α (t + 1) y)))
    (hV2' : ∀ t x y, S2 t x y → ratO.le (ratR.mul θ (ex N (ratR.add Ma (ratR.neg (b (β t x) (β (t + 1) y)))))) (V2 (β t x) (β (t + 1) y))) :
    ReachSwap.StpP ratR ratO V1 V2 α β (fun t x y => ex N (ratR.add F (f t x y)))
      (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ)) P P' T := fun t jj eN x x' y y' p p' => by
  have e2 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add ε' ε')) := nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (nn_add ratR ratO _ _ hε hε)
  have c0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e2 (ex_nn N _ hk.1)) (ratO.mul_nonneg _ _ ϑ0 ϑ0)
  have r0 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (ratR.add F (f t x x'))) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y'))))) :=
    ratO.mul_nonneg _ _ c0 (ratO.mul_nonneg _ _ (ex_nn N _ (hF t x x').1) (ratO.mul_nonneg _ _ (V20 _ _) (V20 _ _)))
  show ratO.le (ratR.mul (ratR.mul (V1 x y) (V1 x' y')) (ex N (ratR.add F (f (t + 1) y y'))))
    (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex N (four ε))) (ratR.mul ϑ ϑ))
      (ratR.mul (ex N (ratR.add F (f t x x'))) (ratR.mul (V2 (α t x) (α (t + 1) y)) (V2 (β t x') (β (t + 1) y')))))
  cases hV1 t x y p with
  | inl z =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
    rw [z]
    lib_ring
  | inr z =>
    cases hV1' t x' y' p' with
    | inl z' =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
      rw [z']
      lib_ring
    | inr z' =>
      rw [z.2, z'.2]
      have u1 := n1 t x y z.1
      have u2 := n2 t x' y' z'.1
      have qq := h3 _ _ _ _ _ _ _ (hB x y) (hB x' y') (hF (t + 1) y y') hk (hF t x x') (hB (α t x) (α (t + 1) y)) (hB (β t x') (β (t + 1) y'))
        (StepNear.near q qa qb f b Ma F α β ε t x x' y y' (hq t jj eN x x' y y') u1.1 u2.1 u1.2 u2.2)
      have v3 := TwGroup.mul2 ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (hB _ _).1)) (ratO.mul_nonneg _ _ θ0 (ex_nn N _ (hB _ _).1)) (hV2 t x y z.1) (hV2' t x' y' z'.1)
      refine ratO.le_trans _ _ _ qq (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 (ex_nn N _ (hF t x x').1)) (to_sub ratR ratO _ _ v3)) ?_)
      generalize V2 (α t x) (α (t + 1) y) = x1
      generalize V2 (β t x') (β (t + 1) y') = x2
      generalize ex N (ratR.add Ma (ratR.neg (b (α t x) (α (t + 1) y)))) = x3
      generalize ex N (ratR.add Ma (ratR.neg (b (β t x') (β (t + 1) y')))) = x4
      generalize ex N (ratR.add F (f t x x')) = x5
      generalize ex N (four ε) = x6
      have hh : ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ) = ratR.one := by
        rw [hθ]
        exact ratR.one_mul _
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) x6) (ratR.mul ϑ ϑ)) x5) (ratR.mul x1 x2))
        (ratR.neg (ratR.mul (ratR.mul (ratR.mul ϑ θ) (ratR.mul ϑ θ)) (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ratR.mul x6 (ratR.mul x5 (ratR.mul x3 x4))))))) ?_ (by lib_ring)
      rw [hh]
      lib_ring
end

/-! ## the lattice -/

section
open ClassPath (Lb)
open GenSwap (Bl E3)
open GenLast (ft)
open VecSol (Vc ze)
open BoxPt (dm Af Cf Df lA lC lD)
open CayLink (sv)
open PtVec (Pt ph En Er Nr Qu shf)
open StpBox (Un Pe rp Sh gt Fl)

variable (nl m : Nat) (X : Nat → H4 Q) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

/-- **one bound for the last terms of all paths** -/
theorem gt_bd {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x)) : ∃ F, ratO.le ratR.zero F ∧ ∀ h : Nat → Vc Q (dm nl m), (∀ t0, ExchUni.S1 ratR ratO (dm nl m) (h t0)) →
    ∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F := by
  have o1 := GaussPos.one_nn ratR ratO
  obtain ⟨F, F0, hF⟩ := pr_bd ratR ratO (lA ratR nl m X a b n s t L P Tr) (lD ratR nl m X a b n s t L P Tr) (lC ratR nl m X a b s t L P) o1
  refine ⟨F, F0, fun h hh t0 x x' => ?_⟩
  have px : ∀ x, ExchUni.S1 ratR ratO (dm nl m) (ph nl m (ι x)) := fun x => LinBd.ph1 ratR ratO PolyLoss.rtQ o1 nl m _ (ui x).h (ui x).g
  cases t0 with
  | zero => exact (hF _ _ _ _ _ (hh 0) (hh 1) (px x) (s1_ng ratR ratO _ _ (px x')) (hh 0)).1
  | succ t0 => exact LinBd.ab_ng ratR ratO _ _ (hF _ _ _ _ _ (hh t0) (hh (t0 + 1)) (px x) (s1_ng ratR ratO _ _ (px x')) (hh (t0 + 1))).2

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (uX : ∀ l, qn ratR (X l) = ratR.one)
  (p : Q) (p0 : ratO.le ratR.zero p) (fP : Fl ratR ratO X P p)
  (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  {S : Type} (ι : S → Pt Q) (ui : ∀ x, Un ratR (ι x))
  (r β' : Q) (r0 : ratO.le ratR.zero r) (β0 : ratO.le ratR.zero β')
  (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b n L P Tr β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b n L P Tr (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)

/-- a kernel which is the truncated weight on the pairs of near points in reach of P1, and 0 at the other pairs -/
def Cu (Ma : Q) (N : Nat) (V1 : S → S → Q) (P1 : Nat → S → Prop) : Prop := ∀ t0 x y, P1 t0 x → V1 x y = ratR.zero ∨ ((Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) ∧ V1 x y = ex N (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y)))))
/-- a kernel which is at least θ times the truncated weight at the shifted pairs -/
def Ab (Ma θ : Q) (N : Nat) (V2 : S → S → Q) (γ : Nat → S → S) : Prop := ∀ t0 x y, (Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) →
  ratO.le (ratR.mul θ (ex N (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι (γ t0 x)) (ι (γ (t0 + 1) y))))))) (V2 (γ t0 x) (γ (t0 + 1) y))

include a0 b0 n0 uX p0 fP hi i0 hl ui r0 β0 ε0 h1 h2 in
/-- **the step inequality with constants chosen first** -/
theorem stpU (Ma M0 ε' F : Q) (hM : ratO.le ratR.zero M0) (hε : ratO.le ratR.zero ε') (F0 : ratO.le ratR.zero F)
    (hF : ∀ h : Nat → Vc Q (dm nl m), (∀ t0, ExchUni.S1 ratR ratO (dm nl m) (h t0)) → ∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F)
    (hB : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (En ratR X a b n s t L P Tr (ι x) (ι y))))) (Kt : Nat) (h3 : ExchUni.Th (ratR.add M0 (ratR.add (ratR.add F F) (four ε))) ε' Kt) :
    ∀ N (h : Nat → Vc Q (dm nl m)),
      (∀ k j, k + j + 1 = N → E3 ratR (Af ratR nl m X a b n s t L P Tr) (Cf ratR nl m X a b s t L P) (Df ratR nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2))) →
      (∀ t0, ExchUni.S1 ratR ratO (dm nl m) (h t0)) → (∀ t0, Sh ratR ratO nl m r (h t0)) →
      ∀ α β : Nat → S → S, (∀ t x, Pe (ι (α t x)) (shf ratR (ι x) (rp ratR nl m iv l (h t)))) → (∀ t x, Pe (ι (β t x)) (shf ratR (ι x) (rp ratR nl m iv l (VecSol.ng ratR _ (h t))))) →
      ∀ (V1 V2 : S → S → Q) (P1 P2 : Nat → S → Prop) (θ ϑ : Q), ratO.le ratR.zero θ → ratO.le ratR.zero ϑ → ratR.mul ϑ θ = ratR.one → (∀ x y, ratO.le ratR.zero (V2 x y)) →
      Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P1 → Cu nl m X a b n s t L P Tr ι β' Ma Kt V1 P2 →
      Ab nl m X a b n s t L P Tr ι β' Ma θ Kt V2 α → Ab nl m X a b n s t L P Tr ι β' Ma θ Kt V2 β →
      (∀ t0 x x', ab ratR ratO (gt nl m X a b n s t L P Tr ι h t0 x x') F) ∧
        ReachSwap.StpP ratR ratO V1 V2 α β (fun t0 x y => ex Kt (ratR.add F (gt nl m X a b n s t L P Tr ι h t0 x y)))
          (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) P1 P2 N := by
  have f4 : ratO.le ratR.zero (four ε) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ ε0 ε0) (nn_add ratR ratO _ _ ε0 ε0)
  have F2 := nn_add ratR ratO _ _ F0 F0
  refine fun N h E hh sh α β eα eβ V1 V2 P1 P2 θ ϑ θ0 ϑ0 hθ V20 c1 c2 d1 d2 => ?_
  have g := hF h hh
  refine ⟨g, ?_⟩
  have hq := GenLast.ex_fin (lA ratR nl m X a b n s t L P Tr) (lD ratR nl m X a b n s t L P Tr) (lC ratR nl m X a b s t L P) h N (fun t s e => E t s e) (PtVec.mu ratR nl m X a b s t L P) (PtVec.nu ratR nl m X a b s t L P)
    (PtVec.mu_ad ratR nl m X a b s t L P) (PtVec.mu_ng ratR nl m X a b s t L P) (PtVec.nu_ad ratR nl m X a b s t L P) (PtVec.nu_ng ratR nl m X a b s t L P)
    (StepPt.Ct ratR (StepRev.bs ratR X) a b s t L P) (fun x : S => ph nl m (ι x))
  exact stpN (fun x y => Qu ratR nl m X a b n s t L P Tr (ph nl m (ι x)) (ph nl m (ι y)))
    (fun t0 x y => Qu ratR nl m X a b n s t L P Tr (VecSol.ad ratR _ (ph nl m (ι x)) (h t0)) (VecSol.ad ratR _ (ph nl m (ι y)) (h (t0 + 1))))
    (fun t0 x y => Qu ratR nl m X a b n s t L P Tr (VecSol.ad ratR _ (ph nl m (ι x)) (VecSol.ng ratR _ (h t0))) (VecSol.ad ratR _ (ph nl m (ι y)) (VecSol.ng ratR _ (h (t0 + 1)))))
    (gt nl m X a b n s t L P Tr ι h) (fun x y => En ratR X a b n s t L P Tr (ι x) (ι y)) Ma F α β N hq ε ε' (ratR.add M0 (ratR.add (ratR.add F F) (four ε))) P1 P2
    (fun _ x y => Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y)) (fun _ x y => Nr ratR ratO nl m β' (ι x) ∧ Nr ratR ratO nl m β' (ι y))
    (fun t0 x y w => StpBox.two nl m X a b n s t L P Tr a0 b0 n0 uX p p0 fP iv l hi i0 hl ι r β' r0 β0 ε h1 h2 x y w.1 w.2 _ _ _ _ (sh t0) (sh (t0 + 1)) (eα t0 x) (eα (t0 + 1) y))
    (fun t0 x y w => StpBox.two nl m X a b n s t L P Tr a0 b0 n0 uX p p0 fP iv l hi i0 hl ι r β' r0 β0 ε h1 h2 x y w.1 w.2 _ _ _ _ (StpBox.sh_ng ratR ratO nl m r _ (sh t0)) (StpBox.sh_ng ratR ratO nl m r _ (sh (t0 + 1))) (eβ t0 x) (eβ (t0 + 1) y))
    hε ⟨f4, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ hM F2) (by lib_ring)⟩
    (fun x y => ⟨(hB x y).1, ratO.le_trans _ _ _ (hB x y).2 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ F2 f4) (by lib_ring))⟩)
    (fun t0 x x' => ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (g t0 x x').2) (by lib_ring),
      of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hM f4) (to_sub ratR ratO _ _ (g t0 x x').1)) (by lib_ring)⟩)
    Kt h3 V1 V2 θ ϑ θ0 ϑ0 hθ V20 c1 c2 d1 d2
end

end ExchUni
#print axioms ExchUni.th_al
#print axioms ExchUni.z1
#print axioms ExchUni.ent
#print axioms ExchUni.co1
#print axioms ExchUni.s1_ng
#print axioms ExchUni.su'
#print axioms ExchUni.cn0
#print axioms ExchUni.bi_bd
#print axioms ExchUni.t3_nn
#print axioms ExchUni.tw_ab
#print axioms ExchUni.lb_ln
#print axioms ExchUni.lb_ln'
#print axioms ExchUni.pr_bd
#print axioms ExchUni.stpN
#print axioms ExchUni.gt_bd
#print axioms ExchUni.stpU
