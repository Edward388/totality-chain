/-
  ym/BoxSlice — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8h): the loss of the slice of a box with conditions on
  numbers only.
    slice   **(tr W^T)² ≤ 2 C₀ tw³ (Cw M)³ Σ_p Σ_q W^T(p, q)², C₀ = (1 + δ')² M₂ R^(2 m) κ^(T−1)**, for the slice of a box with m + 1 sites
  The good values of the three holonomies are ym/BoxGood, the bad ones carry at most the part δ of the trace (GoodTr.bad), and ym/HolMean puts
  them together.  Ψ bounds the largest value of the power of the kernel by the trace (TrNum.top).  No condition on the fibres is left: the
  open statements GoodTr.SmallGood and SliceTree.BoxFib are not used.  The hypotheses are inequalities between numbers and the exactness of
  the finite sums; they are not chosen here.  R^(2 m), κ and M₂ depend on the box, so this is not the statement Band0 with one constant for
  every box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxGood

namespace BoxSlice

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open SlicePath (s1b)
open MoveLocal (ct rp)
open SU2Char (cN)
open HolMove (kk kk_nn)
open HolLoss (Wp)
open GqPoly (dk)
open LinkVol (Z1)
open SmallVol (fM)
open GoodTr (gs tx St)
open BallMass (mu1)
open CellMean (pk)
open BoxLoss (Cw)
open SliceTree (sL tL Lb Pb links closed tree)

section
variable (L : BoxKer.Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (a b : Q)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b (Lb L m) (Pb L m))) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D) (k : Nat)
-- the pairs of values of the holonomies
variable (lam e Q' M : Nat) (hE : M + 11 + 12 * dgr a b (Lb L m) (Pb L m) (N + (d + 1)) ≤ E) (hE' : (m + m + 3 + m) * (dgr a b (Lb L m) (Pb L m) (N + (d + 1)) * 2) ≤ E)
  (hD : (M + 2) + 3 * E + 9 ≤ D)
  (hlam : ratO.le (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b (Lb L m) (Pb L m)) (Mx a b (Lb L m) (Pb L m)))) (SemiConv.pw ratR BlockPick.tw lam))
  (he : lam * (k + k + 1 + 1 + (k + k + 1 + 1)) ≤ 2 ^ e) (he1 : 2 ≤ 2 ^ e) (hd8 : 8 * ((k + k + 1 + 1) * 2 ^ e) ≤ 2 ^ (d + 1)) (hQ1 : 0 < Q')
  (hQ : ratO.le (ratR.mul (cN ratR (16 * ((k + k + 1 + 1) * 2 ^ e))) (BlockPick.Sc a b (MoveLocal.ct (BlockMove.rk m 3) (Lb L m)) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m 3)) (Pb L m)))) (cN ratR (Q' * Q')))
  (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
  (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) 3)) δ) ratR.one)
-- the weight of the small fields
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb L m).length) (cN ratR (Pb L m).length))) ratR.one)
  (M1 M2 : Nat) (e1 β η' : Q) (hβ : ratO.le (ratR.mul (cN ratR M1) (ratR.mul ρ e1)) β) (h1 : ratO.le (PolyCut.pw ratR β M2) η')
  (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')
  (hE1 : dk 4 M1 ≤ E) (hE2 : dk (dk 4 M1) (m + m) ≤ E)
-- the displacements
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (fun _ => true) (Lb L m)) (ct (rp (fun _ => true)) (Pb L m))) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ (d + 1) + 1)) (ExpGain.ex (N + (d + 1) + (N + (d + 1))) c)) (ratR.mul (cN ratR (2 ^ (d + 1))) κ)) (κ0 : ratO.le ratR.zero κ)
variable (μ0 : YMChain.Pos ratR ratO (mu1 w1 l1 θ)) (R : Q) (hR : ratO.le (Z1 ratR w1 l1 (fM ρ M1)) (ratR.mul R (mu1 w1 l1 θ)))

include hV a0 b0 hN w0 w11 hq hx hE hE' hD hlam he he1 hd8 hQ1 hQ hM η0 eη δ0 hδ ρ0 ρ2 hρ hβ h1 hd h2 hE1 hE2 θ0 o1 τ0 c0 hτ hc hκ κ0 μ0 hR in
/-- **the loss of the slice of a box** -/
theorem slice (δ' : Q) (nδ' : ratO.le ratR.zero δ') (Z0 : ratO.le ratR.zero (Z1 ratR w1 l1 (fM ρ M1))) (Ψ : Q)
    (top : ratO.le (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b (Lb L m) (Pb L m)) (Mx a b (Lb L m) (Pb L m)))) (k + k + 1)) (ratR.mul (St (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k) Ψ))
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul η' Ψ)) (ratR.mul δ' δ))
    (hC : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (cN ratR M2) (PolyCut.pw ratR R (m + m))) (kk ratR κ (k + k + 1))))) :
    ratO.le (ratR.mul (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (N + (d + 1)) w1 l1 k) p p)) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (N + (d + 1)) w1 l1 k) p p)))
      (ratR.mul (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (cN ratR M2) (PolyCut.pw ratR R (m + m))) (kk ratR κ (k + k + 1)))) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw))
          (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (cN ratR M2) (PolyCut.pw ratR R (m + m))) (kk ratR κ (k + k + 1)))) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw))) (pk (Cw M) 3))
        (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (N + (d + 1)) w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (N + (d + 1)) w1 l1 k) p q))))) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have h12 : 12 * dgr a b (Lb L m) (Pb L m) (N + (d + 1)) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have S0 : ratO.le ratR.zero (St (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k) := I_nn ratR ratO _ _ (wn_nn w1 w0 3) _ (GoodTr.tx_nn (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k a0 b0 w0)
  have η'0 := ratO.le_trans _ _ _ η0 h2
  have hS' : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b (Lb L m) (Pb L m)) (Mx a b (Lb L m) (Pb L m)))) (k + k + 1))))
      (ratR.mul δ' (ratR.mul δ (St (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k))) := by
    have u1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ one_nn nδ') η'0) (to_sub ratR ratO _ _ top)
    have u2 := ratO.mul_nonneg _ _ S0 (to_sub ratR ratO _ _ hS)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ u1 u2) ?_
    generalize kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b (Lb L m) (Pb L m)) (Mx a b (Lb L m) (Pb L m)))) (k + k + 1) = x1
    generalize St (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k = x2
    lib_ring
  have G := BoxGood.box L m hV a b a0 b0 N d hN w1 l1 w0 w11 E hqE k h12 hE' η η0 eη ρ ρ0 ρ2 hρ M1 M2 e1 β η' hβ h1 hd h2 hE1 hE2 θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 μ0 R hR
    δ δ' nδ' Z0 hS'
  exact HolMean.slice (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N (d + 1) w1 l1 k (gs (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k δ) (links L m hV) (closed L m hV) a0 b0 hN w0 w11 E D hq hx lam e Q' M hE hE' hD (tree L m hV)
    hlam he he1 (Nat.zero_lt_succ d) hd8 hQ1 hQ hM δ δ0 hδ _ hC G (GoodTr.bad (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k a0 b0 w0 w11 δ δ0)
end

end BoxSlice

#print axioms BoxSlice.slice
