/-
  ym/SliceTwo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-6c): the loss of a slice from the loss of its small
  fields with two thresholds.
  The trace of the small fields is cut at d as in ym/SliceCut, the sum of the squares at any d'.
    loss_three  ShiftLoss.loss_two with the condition on the numbers for the whole trace
    ds2         the sum of the squares of the block at x, small fields of the threshold d'
    at_x2       the loss at one value x of the holonomies from t_d(x)² ≤ c D_(d')(x)
    SmallGood2  t_d(x)² ≤ c D_(d')(x) at the good values x: **open**
    good2       **HolMean.GoodHol from SmallGood2**, so HolMean.slice gives the loss of the slice as in ym/GoodTr
  With d' = 2 d + 3 the paths moved by a small displacement are counted in D_(d') (ym/ShiftCut).  Rational numbers.
  Lean 4 core only, no axioms.
-/
import ym.ShiftLoss
import ym.GoodTr

namespace SliceTwo

section
open YMChain UVRec GaussSum CellLoss PathShift CubeMono LargeCut
open SU2Char (cN)
open HolMove (kk kk_nn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P B : Type} (w : P → R) (l : List P) (V : P → P → R) (g : P → R)
variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g0 : ∀ z, O.le K.zero (g z)) (g1 : ∀ z, O.le (g z) K.one)
variable (W1 : sm K w l = K.one) (K0 η : R) (nK : O.le K.zero K0) (VK : ∀ x y, O.le (V x y) K0) (nη : O.le K.zero η)
  (hl : ∀ x z, O.le (K.mul (K.add K.one (K.neg (g z))) (V x z)) (K.mul η K0))
variable (w' : B → R) (l' : List B) (w0' : ∀ y, O.le K.zero (w' y)) (W1' : sm K w' l' = K.one) (e : B → P)
  (h : B → R) (h1 : ∀ y, O.le (h y) K.one) (hh : ∀ y z, O.le (K.mul (K.add K.one (K.neg (h y))) (V (e y) z)) (K.mul η K0))
variable (g' : P → R) (g0' : ∀ z, O.le K.zero (g' z)) (g1' : ∀ z, O.le (g' z) K.one) (h' : B → R) (h0' : ∀ y, O.le K.zero (h' y)) (h1' : ∀ y, O.le (h' y) K.one)

include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' h1 hh g0' g1' h0' h1' in
/-- the loss with two thresholds, the condition on the numbers for the whole trace -/
theorem loss_three (n : Nat) (c δ : R) (nc : O.le K.zero c) (nδ : O.le K.zero δ) (nδ1 : O.le K.zero (K.add K.one δ))
    (hs : O.le (K.mul (tr K l V (ws K w' h) l' e (ws K w g) n) (tr K l V (ws K w' h) l' e (ws K w g) n)) (K.mul c (sq K l V (ws K w' h') l' e (ws K w g') n)))
    (hδ : O.le (K.mul (K.add K.one δ) (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n)))) (K.mul δ (tr K l V w' l' e w n))) :
    O.le (K.mul (tr K l V w' l' e w n) (tr K l V w' l' e w n)) (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul c (sq K l V w' l' e w n))) := by
  have a := SliceCut.tr_le K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h1 hh n
  refine ShiftLoss.loss_two K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h1 hh g' g0' g1' h' h0' h1' n c δ nc nδ1 hs ?_
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hδ) (O.mul_nonneg _ _ nδ (to_sub K O _ _ a))) ?_
  lib_ring
end

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open FlatLoss (join)
open HolMove (kk)
open LargeCut (ws tr sq)
open SliceCut (sg sg0 sg1 wt_cut pt3 ts)
open HolMean (GoodHol)
open GoodTr (gs gd_t tx St)

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one) (d' : Nat)

/-- the sum of the squares of the block at x, small fields of the threshold d' -/
def ds2 (x : Cf ratR j) : Q := sq ratR (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (ws ratR (wn w1 n) (fun y => sg (n + j + m) b P d' (pt3 n j m x y))) (ln l1 n)
  (pt3 n j m x) (ws ratR (wn w1 (n + j + m)) (sg (n + j + m) b P d')) (k + k + 1)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη in
/-- **the loss at one value of the holonomies from the loss of the small fields with two thresholds** -/
theorem at_x2 (c δ : Q) (nc : ratO.le ratR.zero c) (nδ : ratO.le ratR.zero δ) (x : Cf ratR j)
    (hs : ratO.le (ratR.mul (ts v n j m s t a b L P N d w1 l1 k x) (ts v n j m s t a b L P N d w1 l1 k x)) (ratR.mul c (ds2 v n j m s t a b L P N d w1 l1 k d' x)))
    (hδ : ratO.le (ratR.mul (ratR.add ratR.one δ) (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))))) (ratR.mul δ (tb v n j m s t a b L P N (d + 1) w1 l1 k x))) :
    ratO.le (ratR.mul (tb v n j m s t a b L P N (d + 1) w1 l1 k x) (tb v n j m s t a b L P N (d + 1) w1 l1 k x))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) c) (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x)) := by
  have sy := (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + (d + 1)) w1 l1 w0 w11 E hq hE hE' 0).1
  have cut := wt_cut (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 w11 η η0 eη
  have W0 : ∀ p q, ratO.le ratR.zero ((Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p q) := fun p q => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ∀ p q, ratO.le ((Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p q) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := fun p q =>
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd (n + j + m) a b L P a0 b0 (N + (d + 1)) p (ga v (n + j + m) s t h q)).2)
  have r := loss_three ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (sg (n + j + m) b P d) (wn_nn w1 w0 _) W0
    (sg0 (n + j + m) b P d) (sg1 (n + j + m) b P d) (wn_one w1 l1 w11 _) _ η (ratO.le_trans _ _ _ (W0 (cfG ratR _).on (cfG ratR _).on) (WK _ _)) WK η0
    (fun p z => by
      have q := cut z p
      have q' : (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p z = (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) z p := sy p z
      rw [q']
      exact q)
    (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (wn_one w1 l1 w11 n) (pt3 n j m x) (fun y => sg (n + j + m) b P d (pt3 n j m x y))
    (fun y => sg1 _ _ _ _ _) (fun y z => cut (pt3 n j m x y) z)
    (sg (n + j + m) b P d') (sg0 (n + j + m) b P d') (sg1 (n + j + m) b P d') (fun y => sg (n + j + m) b P d' (pt3 n j m x y)) (fun y => sg0 _ _ _ _ _) (fun y => sg1 _ _ _ _ _)
    (k + k + 1) c δ nc nδ (nn_add ratR ratO _ _ one_nn nδ) hs hδ
  exact ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm)

/-- **the loss of the small fields at the good values, two thresholds (open)** -/
def SmallGood2 (δ c : Q) : Prop := ∀ x, gs v n j m s t a b L P N d w1 l1 k δ x = true →
  ratO.le (ratR.mul (ts v n j m s t a b L P N d w1 l1 k x) (ts v n j m s t a b L P N d w1 l1 k x)) (ratR.mul c (ds2 v n j m s t a b L P N d w1 l1 k d' x))

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη in
/-- **the loss at the good values from that of the small fields with two thresholds** -/
theorem good2 (δ c δ' : Q) (nc : ratO.le ratR.zero c) (nδ' : ratO.le ratR.zero δ') (G : SmallGood2 v n j m s t a b L P N d w1 l1 k d' δ c)
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))))) (ratR.mul δ' (ratR.mul δ (St v n j m s t a b L P N d w1 l1 k)))) :
    GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ) (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) := fun x hx' =>
  at_x2 v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' η η0 eη d' c δ' nc nδ' x (G x hx')
    (ratO.le_trans _ _ _ hS (ExpProdTail.mul_le_l ratR ratO δ' nδ' (gd_t (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k) δ x hx')))
end

end SliceTwo

#print axioms SliceTwo.loss_three
#print axioms SliceTwo.at_x2
#print axioms SliceTwo.good2
