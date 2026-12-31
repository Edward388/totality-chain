/-
  ym/PolySg — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7b): the large fields of a slice are dropped with a
  polynomial weight.
  E(z) = |P| − Σ_p re z_p is the energy of the plaquettes, 0 ≤ E ≤ 2 |P|, and ρ ≥ 0 with 2 ρ |P| ≤ 1.
    uq      u(z) = 1 − ρ E(z), in [0, 1]
    gq      g(z) = q(u(z)), q the polynomial of ym/PolyCut: a polynomial in the links with 0 ≤ g ≤ 1
    pcut    **(1 − g(x)) W(x, y) ≤ η' K₀** when M ρ e₁ ≤ θ, θ^M' ≤ η', d + 1 ≤ b e₁ and η ≤ η', η = 2^(−d): the condition hl of
            ym/LargeCut and ym/SliceCut for the weight g in place of the indicator
  The order of the rationals is used through its totality.  That g is a polynomial of bounded degree in the sense of ym/PolyInv is not
  proved here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ShiftCut
import ym.PolyCut

namespace PolySg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open SliceCut (df ve_cut)

section
variable (n : Nat) (P : List (Nat × Nat × Nat × Nat))

theorem df_nn (z : Cf ratR n) : ratO.le ratR.zero (df n P z) := by
  have u := to_sub ratR ratO _ _ (ShiftCut.up_le P (vl ratR n z) (vl_un ratR n z))
  refine of_cert ratR ratO _ _ _ u ?_
  unfold SliceCut.df
  generalize sm ratR (pl ratR (vl ratR n z)) P = S
  generalize cN ratR P.length = c
  lib_ring

theorem df_le (z : Cf ratR n) : ratO.le (df n P z) (ratR.add (cN ratR P.length) (cN ratR P.length)) := by
  have uy := vl_un ratR n z
  have uq' : ∀ w : H4 Q, qn ratR w = ratR.one → qn ratR (qc ratR w) = ratR.one := fun w h => (RectStokes.qn_qc ratR w).trans h
  have um := RectStokes.un_mul ratR
  have m := sm_mo ratR ratO (fun _ => ratR.neg ratR.one) (pl ratR (vl ratR n z)) P (fun p _ => by
    have w := (TrunStep.wb _ (um _ _ (um _ _ (um _ _ (uy p.1) (uy p.2.1)) (uq' _ (uy p.2.2.1))) (uq' _ (uy p.2.2.2)))).1
    refine of_cert ratR ratO _ _ _ w ?_
    show ratR.add (pl ratR (vl ratR n z) p) (ratR.neg (ratR.neg ratR.one)) = ratR.add ratR.one (pl ratR (vl ratR n z) p)
    generalize pl ratR (vl ratR n z) p = r
    lib_ring)
  rw [FlatStep.sm_ct] at m
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ m) ?_
  unfold SliceCut.df
  generalize sm ratR (pl ratR (vl ratR n z)) P = S
  generalize cN ratR P.length = c
  lib_ring

variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)

/-- 1 − ρ E -/
def uq (z : Cf ratR n) : Q := ratR.add ratR.one (ratR.neg (ratR.mul ρ (df n P z)))
/-- the polynomial weight of the small fields -/
def gq (M M' : Nat) (z : Cf ratR n) : Q := PolyCut.q ratR (uq n P ρ z) M M'

include ρ0 hρ in
theorem uq_nn (z : Cf ratR n) : ratO.le ratR.zero (uq n P ρ z) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hρ) (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ (df_le n P z)))) ?_
  unfold uq
  generalize df n P z = e
  generalize (ratR.add (cN ratR P.length) (cN ratR P.length)) = c
  lib_ring

include ρ0 in
theorem uq_le1 (z : Cf ratR n) : ratO.le (uq n P ρ z) ratR.one := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ρ0 (df_nn n P z)) ?_
  unfold uq
  generalize df n P z = e
  lib_ring

include ρ0 hρ in
theorem gq_nn (M M' : Nat) (z : Cf ratR n) : ratO.le ratR.zero (gq n P ρ M M' z) :=
  PolyCut.q_nn ratR ratO one_nn _ (uq_nn n P ρ ρ0 hρ z) (uq_le1 n P ρ ρ0 z) M M'
include ρ0 hρ in
theorem gq_le1 (M M' : Nat) (z : Cf ratR n) : ratO.le (gq n P ρ M M' z) ratR.one :=
  PolyCut.q_le1 ratR ratO one_nn _ (uq_nn n P ρ ρ0 hρ z) (uq_le1 n P ρ ρ0 z) M M'
end

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one) (M M' : Nat) (e1 θ η' : Q)
  (hθ : ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ e1)) θ) (h1 : ratO.le (PolyCut.pw ratR θ M') η') (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')

include a0 b0 hN w0 w11 η0 eη ρ0 hρ hθ h1 hd h2 in
/-- **the kernel at a configuration which the polynomial weight does not keep** -/
theorem pcut (x y : Cf ratR n) : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y)) (ratR.mul η' (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))) := by
  have W0 : ratO.le ratR.zero (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) := I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ratO.le (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) :=
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd n a b L P a0 b0 (N + (d + 1)) x (ga v n s t h y)).2)
  have K00 := ratO.le_trans _ _ _ W0 WK
  have u0 := uq_nn n P ρ ρ0 hρ x
  have u1 := uq_le1 n P ρ ρ0 x
  have g0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) := to_sub ratR ratO _ _ (gq_le1 n P ρ ρ0 hρ M M' x)
  cases ratO.le_total (df n P x) e1 with
  | inl h =>
    have ql : ratO.le (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) (PolyCut.pw ratR (ratR.mul (cN ratR M) (ratR.add ratR.one (ratR.neg (uq n P ρ x)))) M') :=
      PolyCut.q_low ratR ratO one_nn _ u0 u1 M M'
    have cM := SU2CharExp.cN_nn ratR ratO one_nn M
    have ht : ratO.le (ratR.mul (cN ratR M) (ratR.add ratR.one (ratR.neg (uq n P ρ x)))) θ := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hθ) (ratO.mul_nonneg _ _ cM (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ h)))) ?_
      unfold uq
      generalize df n P x = e
      generalize cN ratR M = c
      lib_ring
    have pm := PolyCut.pw_mo ratR ratO one_nn _ θ (ratO.mul_nonneg _ _ cM (to_sub ratR ratO _ _ u1)) ht M'
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ g0 K00 (ratO.le_trans _ _ _ ql (ratO.le_trans _ _ _ pm h1)) WK
  | inr h =>
    have hb : ratO.le (cN ratR (d + 1)) (ratR.mul b (df n P x)) := ratO.le_trans _ _ _ hd (ExpProdTail.mul_le_l ratR ratO b b0 h)
    have z : ratO.le (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) (ratR.mul η (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))) :=
      av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun g => by
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ExpProdTail.mul_le_l ratR ratO η η0 (ve_cut n a b P L a0 b0 N d hN x (ga v n s t g y) hb))
        rw [← ratR.mul_assoc, ratR.mul_comm η, eη, ratR.one_mul])
    have gl : ratO.le (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) ratR.one := by
      refine of_cert ratR ratO _ _ _ (gq_nn n P ρ ρ0 hρ M M' x) ?_
      generalize gq n P ρ M M' x = r
      lib_ring
    have m := PlaqMove.mul_sq ratR ratO _ _ _ _ g0 (ratO.mul_nonneg _ _ η0 K00) gl z
    refine ratO.le_trans _ _ _ m (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h2) K00) ?_)
    generalize (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) = k
    lib_ring
end

end PolySg

#print axioms PolySg.df_le
#print axioms PolySg.gq_nn
#print axioms PolySg.gq_le1
#print axioms PolySg.pcut
