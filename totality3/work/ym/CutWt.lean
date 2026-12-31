/-
  ym/CutWt — T45, CL1-b3 (Band0, region of BandP, step 47m-12x): the weight of the closed paths with a cut step.
  U is the kernel V of the box cut at the energy D of a step and at the tree links with real part < 0, W the kernel averaged over the constant rotations.
    ct_f     a step which is cut has energy ≥ D or a tree link with real part ≤ 0
    fi_b     the weight of a slice with such a tree link is at most 2^(-4 k₀)
    tree     so the kernel is at most e d 2^(-4 k₀) E there, E the largest value of the exponential of the action
    dif      **V - U ≤ η**, if η is at least this number and at least c₀ ex(Ma - D)
    tq_le    **the closed paths with one cut step carry at most η K₀^(n+1)**, for W ≤ K₀ and weights of sum 1
  To compare this with half the trace a lower bound of the trace is needed; it is not proved here.  Lean 4 core only, no axioms.
-/
import ym.BaseCel
import ym.LargeCut

namespace CutWt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn qm qc)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
open SliceGp (Cf vl vl_un Un ax)
open GaugeAct (ul ga)
open EnBase (Cp E0)
open KerPt (tl fi Vp)
open LocKern (al al_t al_i)
open StepCut (te te_1 te_2 ct kc)
open TreeTail (ps)
open TreeWt (Pr tw)
open TrunStep (Ve Mx)
open ExpGain (ex ex_nn)
open StepPair (hf_nn)
open HolMove (kk)

/-- a common factor on the left -/
theorem ml (c x y : Q) (c0 : ratO.le ratR.zero c) (h : ratO.le x y) : ratO.le (ratR.mul c x) (ratR.mul c y) :=
  of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ h)) (by lib_ring)

theorem te_f (a b : Q) (h : te a b = false) : ratO.le b a := by
  cases ratO.le_total a b with
  | inl g =>
    rw [te_2 a b g] at h
    exact Bool.noConfusion h
  | inr g => exact g
theorem al_f (f : Nat → Bool) : ∀ n, al f n = false → ∃ i, i < n ∧ f i = false
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    unfold al at h
    cases e : f n with
    | false => exact ⟨n, Nat.lt_succ_self n, e⟩
    | true =>
      rw [e] at h
      obtain ⟨i, hi, g⟩ := al_f f n h
      exact ⟨i, Nat.lt_succ_of_lt hi, g⟩

section
variable (nl m : Nat) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D : Q)

/-- a tree link of the slice has real part ≤ 0 -/
def Bt (x : Cf ratR nl) : Prop := ∃ i, i < m ∧ ratO.le (vl ratR nl x i).w ratR.zero

/-- **a step which is cut** -/
theorem ct_f (x y : Cp nl m) (h : ct nl m a b n s t L P D x y = false) : ratO.le D (E0 nl m a b n s t L P (tl m (fun i => i)) x y) ∨ Bt nl m x.2 ∨ Bt nl m y.2 := by
  unfold ct at h
  cases q : te (E0 nl m a b n s t L P (tl m (fun i => i)) x y) D with
  | false => exact Or.inl (te_f _ _ q)
  | true =>
    rw [q] at h
    cases q' : al (fun i => te ratR.zero (vl ratR nl x.2 i).w) m with
    | false =>
      obtain ⟨i, hi, g⟩ := al_f _ m q'
      exact Or.inr (Or.inl ⟨i, hi, te_f _ _ g⟩)
    | true =>
      rw [q'] at h
      obtain ⟨i, hi, g⟩ := al_f _ m h
      exact Or.inr (Or.inr ⟨i, hi, te_f _ _ g⟩)

variable (V : Cp nl m → Cp nl m → Q) (c0 Ma η : Q) (Kt : Nat) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (c00 : ratO.le ratR.zero c0) (η0 : ratO.le ratR.zero η)
  (hup : ∀ x y, ratO.le (V x y) (ratR.mul c0 (ex Kt (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))))))
  (hB : ∀ x y : Cp nl m, ratO.le ratR.zero (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))))
  (h1 : ratO.le (ratR.mul c0 (ex Kt (ratR.add Ma (ratR.neg D)))) η) (h2 : ∀ x y : Cp nl m, Bt nl m x.2 ∨ Bt nl m y.2 → ratO.le (V x y) η)

include V0 c00 η0 hup hB h1 h2 in
/-- **the size of what is cut** -/
theorem dif (x y : Cp nl m) : ratO.le (ratR.add (V x y) (ratR.neg (kc nl m a b n s t L P D V x y))) η := by
  unfold kc
  cases e : ct nl m a b n s t L P D x y with
  | true =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ ratR.zero ?_) η0
    show ratR.add (V x y) (ratR.neg (V x y)) = ratR.zero
    generalize V x y = v
    lib_ring
  | false =>
    refine ratO.le_trans _ (V x y) _ (R2aAbs.leq ratR ratO _ _ ?_) ?_
    · show ratR.add (V x y) (ratR.neg ratR.zero) = V x y
      generalize V x y = v
      lib_ring
    · cases ct_f nl m a b n s t L P D x y e with
      | inr g => exact h2 x y g
      | inl g =>
        have mo := TrunStep.ex_mo Kt _ (ratR.add Ma (ratR.neg D)) (hB x y) (by
          refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ g) ?_
          generalize E0 nl m a b n s t L P (tl m (fun i => i)) x y = u
          lib_ring)
        exact ratO.le_trans _ _ _ (hup x y) (ratO.le_trans _ _ _ (ml c0 _ _ c00 mo) h1)
end

/-! ## the tree links -/

theorem pr_l1 : ∀ (m : Nat) (f : Nat → Q), (∀ i, ratO.le ratR.zero (f i) ∧ ratO.le (f i) ratR.one) → ratO.le (Pr m f) ratR.one
  | 0, _, _ => ratO.le_refl _
  | m + 1, f, h => by
    have p := pr_l1 m (fun i => f (i + 1)) (fun i => h (i + 1))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h 0).2) (ratO.mul_nonneg _ _ (h 0).1 (to_sub ratR ratO _ _ p))) ?_
    show ratR.add ratR.one (ratR.neg (ratR.mul (f 0) (Pr m (fun i => f (i + 1))))) = _
    generalize f 0 = x
    generalize Pr m (fun i => f (i + 1)) = y
    lib_ring
theorem pr_i : ∀ (m : Nat) (f : Nat → Q), (∀ i, ratO.le ratR.zero (f i) ∧ ratO.le (f i) ratR.one) → ∀ i, i < m → ratO.le (Pr m f) (f i)
  | 0, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | m + 1, f, h, 0, _ => by
    have p := pr_l1 m (fun i => f (i + 1)) (fun i => h (i + 1))
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (h 0).1 (to_sub ratR ratO _ _ p)) ?_
    show ratR.add (f 0) (ratR.neg (ratR.mul (f 0) (Pr m (fun i => f (i + 1))))) = _
    generalize f 0 = x
    generalize Pr m (fun i => f (i + 1)) = y
    lib_ring
  | m + 1, f, h, i + 1, hi => by
    have p := pr_i m (fun i => f (i + 1)) (fun i => h (i + 1)) i (Nat.lt_of_succ_lt_succ hi)
    have q := TreeBox.pr_nn m (fun i => f (i + 1)) (fun i => (h (i + 1)).1)
    refine ratO.le_trans _ _ _ ?_ p
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (h 0).2) q) ?_
    show ratR.add (Pr m (fun i => f (i + 1))) (ratR.neg (ratR.mul (f 0) (Pr m (fun i => f (i + 1))))) = _
    generalize f 0 = x
    generalize Pr m (fun i => f (i + 1)) = y
    lib_ring

theorem ps_1 (k : Nat) (u : Un ratR) : ratO.le ratR.zero (ps k u) ∧ ratO.le (ps k u) ratR.one := ⟨TreeTail.ps_nn k u, BallMass.pw_l1 _ (BallMass.hx0 u) (BallMass.hx2 u) k⟩

/-- the powers of a smaller number -/
theorem pw_m (x y : Q) (x0 : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ k, ratO.le (PolyCut.pw ratR x k) (PolyCut.pw ratR y k)
  | 0 => ratO.le_refl _
  | k + 1 => TwGroup.mul2 ratR ratO _ _ _ _ x0 (BallMass.pw_nn x x0 k) h (pw_m x y x0 h k)

/-- the weight of the bad tree links -/
def rb (k : Nat) : Q := PolyCut.pw ratR WedgeLoss.hf k

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (k0 : Nat) (d e : Q) (Kt : Nat)

theorem fi_1 (x : Cf ratR nl) : ratO.le ratR.zero (fi nl m k0 x) ∧ ratO.le (fi nl m k0 x) ratR.one :=
  ⟨TreeBox.pr_nn m _ (fun i => (ps_1 (k0 * 4) (ul nl x i)).1), pr_l1 m _ (fun i => ps_1 (k0 * 4) (ul nl x i))⟩

/-- **a slice with a bad tree link has a small weight** -/
theorem fi_b (x : Cf ratR nl) (h : Bt nl m x) : ratO.le (fi nl m k0 x) (rb (k0 * 4)) := by
  obtain ⟨i, hi, g⟩ := h
  refine ratO.le_trans _ _ _ (pr_i m (fun i => ps (k0 * 4) (ul nl x i)) (fun i => ps_1 (k0 * 4) (ul nl x i)) i hi) (pw_m _ _ (BallMass.hx0 _) ?_ (k0 * 4))
  have g' : ratO.le (ul nl x i).1.w ratR.zero := by
    rw [GaugeAct.ul_vl]
    exact g
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hf_nn (to_sub ratR ratO _ _ g')) ?_
  unfold BallMass.hx1
  generalize (ul nl x i).1.w = w
  lib_ring

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (ed0 : ratO.le ratR.zero (ratR.mul e d)) (Ex : Q)
  (hE : ∀ x y : Cf ratR nl, ratO.le (Ve nl (ratR.add a a) (ratR.add b b) L P0 Kt x y) Ex)

include a0 b0 ed0 hE in
/-- **the kernel at a bad tree link** -/
theorem tree (x y : Cp nl m) (h : Bt nl m x.2 ∨ Bt nl m y.2) : ratO.le (Vp nl m a b s t L P0 k0 d e Kt x y) (ratR.mul (ratR.mul e d) (ratR.mul (rb (k0 * 4)) Ex)) := by
  have vn := TrunStep.ve_nn nl (ratR.add a a) (ratR.add b b) L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) Kt x.2 (ga m nl s t y.1 y.2)
  have fx := fi_1 nl m k0 x.2
  have fy := fi_1 nl m k0 y.2
  have ff : ratO.le (ratR.mul (fi nl m k0 x.2) (fi nl m k0 y.2)) (rb (k0 * 4)) := by
    cases h with
    | inl h =>
      refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ fx.1 (to_sub ratR ratO _ _ fy.2)) ?_) (fi_b nl m k0 x.2 h)
      generalize fi nl m k0 x.2 = u
      generalize fi nl m k0 y.2 = v
      lib_ring
    | inr h =>
      refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ fy.1 (to_sub ratR ratO _ _ fx.2)) ?_) (fi_b nl m k0 y.2 h)
      generalize fi nl m k0 x.2 = u
      generalize fi nl m k0 y.2 = v
      lib_ring
  exact ml _ _ _ ed0 (TwGroup.mul2 ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ fx.1 fy.1) vn ff (hE _ _))
end

/-! ## the closed paths -/

section
open YMChain
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V U W : A → A → R)

/-- **the weight of the closed paths with one cut step** -/
theorem tq_le (η K0 : R) (h : ∀ x y, O.le (K.add (V x y) (K.neg (U x y))) η) (w0 : ∀ z, O.le K.zero (w z)) (W1 : sm K w l = K.one) (W0 : ∀ x y, O.le K.zero (W x y))
    (η0 : O.le K.zero η) (nK : O.le K.zero K0) (WK : ∀ x y, O.le (W x y) K0) (n : Nat) : O.le (OneAv.Tq K w l V U W n) (K.mul η (kk K K0 n)) := by
  have Pn := PathShift.pow_nn K O w W l w0 W0
  have c := LargeCut.av_c K w l W1 (K.mul η (kk K K0 n))
  refine O.le_trans _ _ _ ?_ (R2aAbs.leq K O _ _ c)
  refine I_mo K O w l w0 _ _ (fun y => ?_)
  refine O.le_trans _ _ _ ?_ (R2aAbs.leq K O _ _ c)
  refine I_mo K O w l w0 _ _ (fun z => ?_)
  have p := LargeCut.pow_le K O w l W w0 W0 W1 K0 nK WK n z y
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (h y z)) (Pn n z y)) (O.mul_nonneg _ _ η0 (to_sub K O _ _ p))) ?_
  generalize pow K w W l n z y = x1
  generalize kk K K0 n = x2
  lib_ring
end

end CutWt
#print axioms CutWt.ml
#print axioms CutWt.te_f
#print axioms CutWt.al_f
#print axioms CutWt.ct_f
#print axioms CutWt.dif
#print axioms CutWt.pr_l1
#print axioms CutWt.pr_i
#print axioms CutWt.ps_1
#print axioms CutWt.pw_m
#print axioms CutWt.fi_1
#print axioms CutWt.fi_b
#print axioms CutWt.tree
#print axioms CutWt.tq_le
