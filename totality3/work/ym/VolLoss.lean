/-
  ym/VolLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8d): the loss of the slice at the good values of the
  holonomies, without the open statement on the small fields.
    vol_x   μ_n t(x)² ≤ (1 + δ')² (M' Z^r) κ^(T+1) D(x) when (1 + δ') η' K₀^(T+1) ≤ δ' t(x): ym/EndLoss with the volume of the small fields
            from ym/SmallVol and the average over the displacements from ym/BallEnd
    good    **HolMean.GoodHol with the constant (1 + δ')² (M' Z^r) κ^(T+1) B, 1 ≤ B μ_n**, at the values with t(x) ≥ δ times the average
  GoodTr.SmallGood and its variants are not used.  What is left: r = n plaquettes which fix the last n links one after the other for the
  slice of a box, and the size of the constant.  κ^(T+1), Z^r and B depend on the number of links: this is a bound for each box.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.EndLoss
import ym.SmallVol
import ym.BallEnd
import ym.GoodTr

namespace VolLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open SlicePath (s1b)
open MoveLocal (ct rp)
open SU2Char (cN)
open HolMove (kk kk_nn)
open HolLoss (Wp)
open SliceCut (pt3)
open TrFloor (un un0 un1 mun)
open PolySg (gq gq_nn gq_le1 pcut)
open GqPoly (dk)
open LinkVol (Pe Z1)
open SmallVol (fM small_vol)
open HolMean (GoodHol)
open GoodTr (gs gd_t tx St)

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
-- the weight of the small fields
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
  (M M' : Nat) (e1 β η' : Q) (hβ : ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ e1)) β) (h1 : ratO.le (PolyCut.pw ratR β M') η')
  (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')
-- the plaquettes which fix the links
variable (r : List (Nat × (Nat × Nat × Nat × Nat))) (hr : Pe n (m + j) r)
  (hs : ∀ h : Nat × Nat × Nat × Nat → Q, (∀ p, ratO.le ratR.zero (h p)) → ratO.le (sm ratR (fun q => h q.2) r) (sm ratR h P))
  (hE1 : dk 4 M ≤ E) (hE2 : dk (dk 4 M) r.length ≤ E)
-- the displacements
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (fun _ => true) L) (ct (rp (fun _ => true)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ (d + 1) + 1)) (ExpGain.ex (N + (d + 1) + (N + (d + 1))) c)) (ratR.mul (cN ratR (2 ^ (d + 1))) κ)) (κ0 : ratO.le ratR.zero κ)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη ρ0 ρ2 hρ hβ h1 hd h2 hr hs hE1 hE2 θ0 o1 τ0 c0 hτ hc hκ κ0 in
/-- **the loss at one value of the holonomies** -/
theorem vol_x (δ' : Q) (nδ' : ratO.le ratR.zero δ') (x : Cf ratR j)
    (hδ : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)))) (ratR.mul δ' (tb v n j m s t a b L P N (d + 1) w1 l1 k x))) :
    ratO.le (ratR.mul (mun θ w1 l1 n) (ratR.mul (tb v n j m s t a b L P N (d + 1) w1 l1 k x) (tb v n j m s t a b L P N (d + 1) w1 l1 k x)))
      (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (cN ratR M') (PolyCut.pw ratR (Z1 ratR w1 l1 (fM ρ M)) r.length)) (ratR.mul (kk ratR κ (k + k + 1)) (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x)))) := by
  have W0 : ∀ p q, ratO.le ratR.zero ((Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p q) := fun p q => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ∀ p q, ratO.le ((Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) p q) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := fun p q =>
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd (n + j + m) a b L P a0 b0 (N + (d + 1)) p (ga v (n + j + m) s t h q)).2)
  have K00 : ratO.le ratR.zero (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := ratO.le_trans _ _ _ (W0 (cfG ratR _).on (cfG ratR _).on) (WK _ _)
  have P0 : ∀ p q, ratO.le ratR.zero ((Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k) p q) := pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _) W0 (k + k + 1)
  have cut := pcut (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 w11 η η0 eη ρ ρ0 hρ M M' e1 β η' hβ h1 hd h2
  have G0 := gq_nn (n + j + m) P ρ ρ0 hρ M M'
  have G1 := gq_le1 (n + j + m) P ρ ρ0 hρ M M'
  have lk := EndLoss.leak ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (gq (n + j + m) P ρ M M') (wn_nn w1 w0 _) W0
    (wn_one w1 l1 w11 _) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) η' K00 WK (ratO.le_trans _ _ _ η0 h2) cut (k + k)
  have M0 : ratO.le ratR.zero (mun θ w1 l1 n) := I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (un0 θ n)
  have be := BallEnd.ball_end v n j m s t a b L P hL hP a0 b0 N (d + 1) hN w1 l1 w0 w11 E hq k hE hE' θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 x
  have r0 := EndLoss.end_loss ratR ratO (gq (n + j + m) P ρ M M') (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (fun y => pt3 n j m x y) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k) G0 G1 rtQ one_nn P0
    (mun θ w1 l1 n) (kk ratR κ (k + k + 1)) δ' (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))) M0 nδ' be (wn_one w1 l1 w11 n) (fun y => lk _ _) hδ
  have S := small_vol n j m P ρ ρ0 ρ2 hρ M M' w1 l1 w0 w11 E hq r hr hs hE1 hE2 x
  have D0 : ratO.le ratR.zero (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x) := I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun y => I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun y' => TwistGap.sq0 ratR ratO _))
  have d1 := nn_add ratR ratO _ _ one_nn nδ'
  refine ratO.le_trans _ _ _ r0 (ExpProdTail.mul_le_l ratR ratO _ (ratO.mul_nonneg _ _ d1 d1) ?_)
  exact ratO.mul_le_mul_right _ _ _ S (ratO.mul_nonneg _ _ (kk_nn ratR ratO κ κ0 _) D0)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη ρ0 ρ2 hρ hβ h1 hd h2 hr hs hE1 hE2 θ0 o1 τ0 c0 hτ hc hκ κ0 in
/-- **the loss at the good values** -/
theorem good (δ δ' B : Q) (nδ' : ratO.le ratR.zero δ') (nB : ratO.le ratR.zero B) (hB : ratO.le ratR.one (ratR.mul B (mun θ w1 l1 n)))
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)))) (ratR.mul δ' (ratR.mul δ (St v n j m s t a b L P N d w1 l1 k)))) :
    GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ)
      (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (ratR.mul (cN ratR M') (PolyCut.pw ratR (Z1 ratR w1 l1 (fM ρ M)) r.length)) (kk ratR κ (k + k + 1))) B)) := fun x hx => by
  have g := gd_t (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k) δ x hx
  have q := vol_x v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' η η0 eη ρ ρ0 ρ2 hρ M M' e1 β η' hβ h1 hd h2 r hr hs hE1 hE2 θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0
    δ' nδ' x (ratO.le_trans _ _ _ hS (ExpProdTail.mul_le_l ratR ratO δ' nδ' g))
  have T2 := SphPos.sq0 (tb v n j m s t a b L P N (d + 1) w1 l1 k x)
  show ratO.le (ratR.mul (tb v n j m s t a b L P N (d + 1) w1 l1 k x) (tb v n j m s t a b L P N (d + 1) w1 l1 k x)) (ratR.mul _ (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ T2 (to_sub ratR ratO _ _ hB)) (ratO.mul_nonneg _ _ nB (to_sub ratR ratO _ _ q))) ?_
  generalize (tb v n j m s t a b L P N (d + 1) w1 l1 k x) = tt
  generalize (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x) = h
  generalize (ratR.mul (cN ratR M') (PolyCut.pw ratR (Z1 ratR w1 l1 (fM ρ M)) r.length)) = S
  generalize kk ratR κ (k + k + 1) = κ'
  generalize mun θ w1 l1 n = μ
  lib_ring
end

end VolLoss

#print axioms VolLoss.vol_x
#print axioms VolLoss.good
