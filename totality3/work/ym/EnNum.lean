/-
  ym/EnNum — T45, CL1-b3 (Band0, region of BandP, step 47m-14g): the bounds of the energy of a step from one condition K₀ ≥ J.
  J is the length of the list of the tree links of two slices, each link 4 k₀ times, and Ma = K₀ + 2 M', M' the bound of the action.
    ar_bd    the argument of the exponential lies in [0, 2 M']
    ar_ma    with K₀ added it is at most Ma
    z_bd     **the exponent Ma − E lies in [0, Ma]**, if K₀ ≥ J
    v_th     **V ≤ θ exp(Ma − E) with the same θ = cp ε (J + 1) for all pairs of points**
    b3_ma, b6_ma    the numbers of ym/LoBox are at most Ma for links with number ≤ 1/2
  These are the hypotheses hw, hz, hz1, hθ of ym/BoxCut, ym/BoxBase and ym/CutSize.  Lean 4 core only, no axioms.
-/
import ym.CutSize

namespace EnNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open EnBase (Cp E0)
open KerPt (tl Vp lx ar Ma tt_b mem_ap all_ll)
open SU2Char (cN)
open GaugeAct (ul Cl)
open ExpGain (ex)
open ExpSwap (Bd)
open TreeExp (T4 cp S1 S2 Un1)
open TrunStep (Mx)
open LoBox (ln len_ap len_ll B3 B6)

/-- the length of the list of the tree links -/
def J (m k0 : Nat) : Nat := ln (k0 * 4) m + ln (k0 * 4) m

theorem s2_s1 : ∀ l, Un1 l → ratO.le (S2 l) (S1 l)
  | [], _ => ratO.le_refl _
  | t :: l, h => by
    have a := ratO.mul_nonneg _ _ (h t (List.Mem.head _)).1 (to_sub ratR ratO _ _ (h t (List.Mem.head _)).2)
    have b := s2_s1 l (fun s g => h s (List.Mem.tail _ g))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (to_sub ratR ratO _ _ b)) ?_
    show ratR.add (ratR.add t (S1 l)) (ratR.neg (ratR.add (ratR.mul t t) (S2 l))) = _
    generalize S1 l = u
    generalize S2 l = v
    lib_ring

section
variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → Cl nl s t p)
  (k0 : Nat) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)

theorem lx_un (x y : Cp nl m) : Un1 (lx nl m k0 x y) := fun u hu => by
  cases mem_ap _ _ _ hu with
  | inl h => exact all_ll (fun u => ratO.le ratR.zero u ∧ ratO.le u ratR.one) _ m _ (fun i _ => tt_b _) u h
  | inr h => exact all_ll (fun u => ratO.le ratR.zero u ∧ ratO.le u ratR.one) _ m _ (fun i _ => tt_b _) u h

theorem lx_len (x y : Cp nl m) : (lx nl m k0 x y).length = J m k0 := by
  unfold lx J
  rw [len_ap, len_ll, len_ll]

theorem s1_J (x y : Cp nl m) : ratO.le (S1 (lx nl m k0 x y)) (cN ratR (J m k0)) := by
  have h := LoBox.s1_b ratR.one _ (lx_un nl m k0 x y)
  rw [lx_len] at h
  refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
  generalize cN ratR (J m k0) = u
  lib_ring

include hL hP a0 b0 in
/-- **the argument of the exponential** -/
theorem ar_bd (x y : Cp nl m) : ratO.le ratR.zero (ar nl m a b s t L P0 x y) ∧
    ratO.le (ar nl m a b s t L P0 x y) (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P0) (Mx (ratR.add a a) (ratR.add b b) L P0)) := by
  have h := TrunStep.ax_bd nl (ratR.add a a) (ratR.add b b) L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0) x.2 (GaugeAct.ga m nl s t y.1 y.2)
  rw [KerPt.arg nl m a b s t L P0 hL hP x y] at h
  exact h

variable (K0 : Q) (hJ : ratO.le (cN ratR (J m k0)) K0)

include a0 b0 in
theorem mx2 : ratO.le ratR.zero (ratR.add (Mx (ratR.add a a) (ratR.add b b) L P0) (Mx (ratR.add a a) (ratR.add b b) L P0)) := by
  have X0 := BoxNum.mx0 (ratR.add a a) (ratR.add b b) L P0 (nn_add ratR ratO _ _ a0 a0) (nn_add ratR ratO _ _ b0 b0)
  exact nn_add ratR ratO _ _ X0 X0

include hJ in
theorem k0_nn : ratO.le ratR.zero K0 := ratO.le_trans _ _ _ (CellPick.cn_nn (J m k0)) hJ

include a0 b0 in
theorem k0_ma : ratO.le K0 (Ma a b L P0 K0) := by
  refine of_cert ratR ratO _ _ _ (mx2 a b L P0 a0 b0) ?_
  rw [CutSize.ma_e]
  generalize ratR.add (Mx (ratR.add a a) (ratR.add b b) L P0) (Mx (ratR.add a a) (ratR.add b b) L P0) = u
  lib_ring

include hL hP a0 b0 in
theorem ar_ma (x y : Cp nl m) : ratO.le (ratR.add K0 (ar nl m a b s t L P0 x y)) (Ma a b L P0 K0) := by
  rw [CutSize.ma_e]
  exact ratO.add_le_add _ _ _ _ (ratO.le_refl _) (ar_bd nl m a b s t L P0 hL hP a0 b0 x y).2

include hL hP a0 b0 hJ in
theorem ar_M (x y : Cp nl m) : Bd (Ma a b L P0 K0) (ar nl m a b s t L P0 x y) := by
  have h := ar_bd nl m a b s t L P0 hL hP a0 b0 x y
  refine ⟨h.1, ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (k0_nn m k0 K0 hJ) ?_) (ar_ma nl m a b s t L P0 hL hP a0 b0 K0 x y)⟩
  generalize ar nl m a b s t L P0 x y = u
  lib_ring

include hL hP a0 b0 hJ in
/-- **the exponent of a step** -/
theorem z_bd (x y : Cp nl m) : Bd (Ma a b L P0 K0) (ratR.add (Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y))) := by
  have g := ar_bd nl m a b s t L P0 hL hP a0 b0 x y
  have g2 := ar_ma nl m a b s t L P0 hL hP a0 b0 K0 x y
  have u1 := lx_un nl m k0 x y
  have b1 := ratO.le_trans _ _ _ (s1_J nl m k0 x y) hJ
  have b2 := LoBox.s2_0 (lx nl m k0 x y)
  have b3 := s2_s1 _ u1
  rw [KerPt.en_a nl m a b s t L P0 k0 K0 x y]
  unfold TreeExp.Bt
  constructor
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ g.1 b2) (to_sub ratR ratO _ _ b1)) ?_
    generalize ar nl m a b s t L P0 x y = x1
    generalize S1 (lx nl m k0 x y) = x2
    generalize S2 (lx nl m k0 x y) = x3
    lib_ring
  · refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b3) ?_) g2
    generalize ar nl m a b s t L P0 x y = x1
    generalize S1 (lx nl m k0 x y) = x2
    generalize S2 (lx nl m k0 x y) = x3
    lib_ring

variable (Kt : Nat) (d e ε : Q) (hε : ratO.le ratR.zero ε)

include hL hP a0 b0 hJ hε in
/-- **the kernel from above, with one constant** -/
theorem v_th (T : T4 (Ma a b L P0 K0) ε Kt) (hd : ratR.mul e d = ex Kt K0) (x y : Cp nl m) :
    ratO.le (Vp nl m a b s t L P0 k0 d e Kt x y) (ratR.mul (cp ε (J m k0 + 1)) (ex Kt (ratR.add (Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y))))) := by
  have k1 := k0_nn m k0 K0 hJ
  have k2 := k0_ma a b L P0 a0 b0 K0
  have h := KerPt.v_up nl m a b s t L P0 hL hP k0 d e Kt (Ma a b L P0 K0) ε K0 (ratO.le_trans _ _ _ k1 k2) hε ⟨k1, k2⟩ (ar_M nl m a b s t L P0 hL hP k0 a0 b0 K0 hJ) (z_bd nl m a b s t L P0 hL hP k0 a0 b0 K0 hJ) T hd x y
    (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (s1_J nl m k0 x y) hJ) k2)
  rw [lx_len] at h
  exact h

variable (τ : Q) (τ0 : ratO.le ratR.zero τ) (τ1 : ratO.le (ratR.add τ τ) ratR.one)

include τ0 τ1 in
/-- the algebra of the two numbers -/
theorem sq_h : ratO.le (ratR.mul τ τ) (ratR.mul WedgeLoss.hf τ) ∧ ratO.le τ WedgeLoss.hf := by
  have hf : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := WedgeLoss.hf2
  have h0 : ratO.le ratR.zero WedgeLoss.hf := StepPair.hf_nn
  have t : ratO.le τ WedgeLoss.hf := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h0 (to_sub ratR ratO _ _ τ1)) ?_
    generalize WedgeLoss.hf = c at hf
    rw [← hf]
    refine Eq.trans (b := ratR.add (ratR.mul c (ratR.add c c)) (ratR.neg (ratR.mul (ratR.add c c) τ))) ?_ (by lib_ring)
    rw [hf]
    lib_ring
  refine ⟨of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ τ0 (to_sub ratR ratO _ _ t)) ?_, t⟩
  generalize WedgeLoss.hf = c
  lib_ring

include τ0 τ1 a0 b0 hJ in
theorem b3_ma : ratO.le (B3 (J m k0) τ) (Ma a b L P0 K0) := by
  have hf : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := WedgeLoss.hf2
  have q := sq_h τ τ0 τ1
  have j0 := CellPick.cn_nn (J m k0)
  refine ratO.le_trans _ _ _ (ratO.le_trans _ _ _ ?_ hJ) (k0_ma a b L P0 a0 b0 K0)
  have p1 := ratO.mul_nonneg _ _ j0 (to_sub ratR ratO _ _ q.1)
  have p2 := ratO.mul_nonneg _ _ j0 (to_sub ratR ratO _ _ τ1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p1 p1) p2) ?_
  unfold B3
  generalize cN ratR (J m k0) = j
  generalize WedgeLoss.hf = c at hf
  refine Eq.trans (b := ratR.add (ratR.add j (ratR.neg (ratR.add (ratR.mul j τ) (ratR.add (ratR.mul j (ratR.mul τ τ)) (ratR.mul j (ratR.mul τ τ)))))) (ratR.mul (ratR.mul j τ) (ratR.add (ratR.add c c) (ratR.neg ratR.one)))) ?_ (by lib_ring)
  rw [hf]
  lib_ring

include τ0 τ1 a0 b0 hJ in
theorem b6_ma : ratO.le (B6 (J m k0) τ) (Ma a b L P0 K0) := by
  have q := sq_h τ τ0 τ1
  have j0 := CellPick.cn_nn (J m k0)
  refine ratO.le_trans _ _ _ ?_ (b3_ma m a b L P0 k0 a0 b0 K0 hJ τ τ0 τ1)
  have s : ratO.le (ratR.mul τ τ) τ := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ τ0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ τ1) τ0)) ?_
    lib_ring
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ j0 (to_sub ratR ratO _ _ s)) ?_
  unfold B3 B6
  generalize cN ratR (J m k0) = j
  lib_ring
end

end EnNum
#print axioms EnNum.s2_s1
#print axioms EnNum.lx_un
#print axioms EnNum.lx_len
#print axioms EnNum.s1_J
#print axioms EnNum.ar_bd
#print axioms EnNum.mx2
#print axioms EnNum.k0_nn
#print axioms EnNum.k0_ma
#print axioms EnNum.ar_ma
#print axioms EnNum.ar_M
#print axioms EnNum.z_bd
#print axioms EnNum.v_th
#print axioms EnNum.sq_h
#print axioms EnNum.b3_ma
#print axioms EnNum.b6_ma
