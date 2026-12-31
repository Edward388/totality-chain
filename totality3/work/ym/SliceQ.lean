/-
  ym/SliceQ — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7d): the loss of a slice from the loss of its small
  fields, the small fields taken with the polynomial weight g of ym/PolySg in place of the indicator of ym/SliceCut.
    tsq, dsq    the trace and the sum of the squares of the block at x with the weight g on the end points and on the intermediate points
    at_xq       the loss at one value x of the holonomies from t_g(x)² ≤ c D_g(x), when (1 + δ) T η' K₀^T ≤ δ t(x)
    SmallGoodQ  t_g(x)² ≤ c D_g(x) at the good values x: **open**
    goodq       **HolMean.GoodHol from SmallGoodQ**, so HolMean.slice gives the loss of the slice as in ym/GoodTr
  Here η' bounds both θ^M' (the weight is not 1 at small energies) and 2^(−d) (the kernel at large energies), see PolySg.pcut.  Since g is
  a polynomial (ym/GqPoly), the kernel with the weight g can be moved as in ym/HolCut.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PolySg
import ym.GoodTr

namespace SliceQ

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open FlatLoss (join)
open HolMove (kk)
open LargeCut (ws tr sq)
open SliceCut (pt3 loss3)
open PolySg (gq gq_nn gq_le1 pcut)
open HolMean (GoodHol)
open GoodTr (gs gd_t tx St)

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one) (M M' : Nat) (e1 θ η' : Q)
  (hθ : ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ e1)) θ) (h1 : ratO.le (PolyCut.pw ratR θ M') η') (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')

/-- the trace of the block at x with the polynomial weight -/
def tsq (x : Cf ratR j) : Q := tr ratR (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (ws ratR (wn w1 n) (fun y => (gq (n + j + m) P ρ M M') (pt3 n j m x y))) (ln l1 n)
  (pt3 n j m x) (ws ratR (wn w1 (n + j + m)) (gq (n + j + m) P ρ M M')) (k + k + 1)
/-- the sum of the squares of the block at x with the polynomial weight -/
def dsq (x : Cf ratR j) : Q := sq ratR (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (ws ratR (wn w1 n) (fun y => (gq (n + j + m) P ρ M M') (pt3 n j m x y))) (ln l1 n)
  (pt3 n j m x) (ws ratR (wn w1 (n + j + m)) (gq (n + j + m) P ρ M M')) (k + k + 1)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη ρ0 hρ hθ h1 hd h2 in
/-- **the loss at one value of the holonomies from the loss of the small fields with the polynomial weight** -/
theorem at_xq (c δ : Q) (nc : ratO.le ratR.zero c) (nδ : ratO.le ratR.zero δ) (x : Cf ratR j)
    (hs : ratO.le (ratR.mul (tsq v n j m s t a b L P N d w1 l1 k ρ M M' x) (tsq v n j m s t a b L P N d w1 l1 k ρ M M' x)) (ratR.mul c (dsq v n j m s t a b L P N d w1 l1 k ρ M M' x)))
    (hδ : ratO.le (ratR.mul (ratR.add ratR.one δ) (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))))) (ratR.mul δ (tb v n j m s t a b L P N (d + 1) w1 l1 k x))) :
    ratO.le (ratR.mul (tb v n j m s t a b L P N (d + 1) w1 l1 k x) (tb v n j m s t a b L P N (d + 1) w1 l1 k x))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) c) (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x)) := by
  have sy := (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + (d + 1)) w1 l1 w0 w11 E hq hE hE' 0).1
  have cut := pcut (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 w11 η η0 eη ρ ρ0 hρ M M' e1 θ η' hθ h1 hd h2
  have W0 : ∀ p q, ratO.le ratR.zero ((Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p q) := fun p q => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ∀ p q, ratO.le ((Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p q) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := fun p q =>
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd (n + j + m) a b L P a0 b0 (N + (d + 1)) p (ga v (n + j + m) s t h q)).2)
  have G0 := gq_nn (n + j + m) P ρ ρ0 hρ M M'
  have G1 := gq_le1 (n + j + m) P ρ ρ0 hρ M M'
  have r := loss3 ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (gq (n + j + m) P ρ M M') (wn_nn w1 w0 _) W0
    G0 G1 (wn_one w1 l1 w11 _) _ η' (ratO.le_trans _ _ _ (W0 (cfG ratR _).on (cfG ratR _).on) (WK _ _)) WK (ratO.le_trans _ _ _ η0 h2)
    (fun p z => by
      have q := cut z p
      have q' : (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p z = (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) z p := sy p z
      rw [q']
      exact q)
    (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (wn_one w1 l1 w11 n) (pt3 n j m x) (fun y => (gq (n + j + m) P ρ M M') (pt3 n j m x y))
    (fun y => G0 _) (fun y => G1 _) (fun y z => cut (pt3 n j m x y) z) (k + k + 1) c δ nc nδ (nn_add ratR ratO _ _ one_nn nδ) hs hδ
  exact ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm)

/-- **the loss of the small fields at the good values, polynomial weight (open)** -/
def SmallGoodQ (δ c : Q) : Prop := ∀ x, gs v n j m s t a b L P N d w1 l1 k δ x = true →
  ratO.le (ratR.mul (tsq v n j m s t a b L P N d w1 l1 k ρ M M' x) (tsq v n j m s t a b L P N d w1 l1 k ρ M M' x)) (ratR.mul c (dsq v n j m s t a b L P N d w1 l1 k ρ M M' x))

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη ρ0 hρ hθ h1 hd h2 in
/-- **the loss at the good values from that of the small fields with the polynomial weight** -/
theorem goodq (δ c δ' : Q) (nc : ratO.le ratR.zero c) (nδ' : ratO.le ratR.zero δ') (G : SmallGoodQ v n j m s t a b L P N d w1 l1 k ρ M M' δ c)
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))))) (ratR.mul δ' (ratR.mul δ (St v n j m s t a b L P N d w1 l1 k)))) :
    GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ) (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) := fun x hx' =>
  at_xq v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' η η0 eη ρ ρ0 hρ M M' e1 θ η' hθ h1 hd h2 c δ' nc nδ' x (G x hx')
    (ratO.le_trans _ _ _ hS (ExpProdTail.mul_le_l ratR ratO δ' nδ' (gd_t (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k) δ x hx')))
end

end SliceQ

#print axioms SliceQ.at_xq
#print axioms SliceQ.goodq
