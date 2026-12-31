/-
  ym/BoxGood — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8g): the loss of the slice of a box at the good values of
  the holonomies.
    mun_p   the weight of the near configurations of n links is the n-th power of that of one link
    ratio   Z ≤ R μ₁ when 24 (2 k + 1)³ ≤ R² (M + 1)(M + 2)(M + 3) (2 ρ)³ (ym/LinkMass and ym/BallMass)
    good    **HolMean.GoodHol with the constant (1 + δ')² M' R^r κ^(T+1)**, for a list of r = n plaquettes as in ym/VolLoss
    box     **the same for the slice of a box**, with the plaquettes of ym/BoxPeel: no hypothesis on plaquettes is left
  The weight of the ball does not appear in the constant.  R^(2 m) and κ depend on the box.  The numbers are not chosen here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.VolLoss
import ym.BallMass
import ym.BoxPeel

namespace BoxGood

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open SlicePath (s1b)
open MoveLocal (ct rp)
open SU2Char (cN)
open HolMove (kk kk_nn)
open TrFloor (mun mun_s mun_0)
open GqPoly (dk)
open LinkVol (Pe Z1)
open SmallVol (fM)
open HolMean (GoodHol)
open GoodTr (gs gd_t tx St)
open BallMass (mu1 cn0 cn1 pw_nn)
open SliceTree (sL tL Lb Pb links closed)

/-! ## the ratio of the volumes -/

section
variable (θ : Q) (w1 : Un ratR → Q) (l1 : List (Un ratR))

theorem mun_p : ∀ n, mun θ w1 l1 n = PolyCut.pw ratR (mu1 w1 l1 θ) n
  | 0 => mun_0 w1 l1 θ
  | n + 1 => by
    rw [mun_s, mun_p n]
    rfl

variable (D : Nat) (hx : ChiExp.Exa w1 l1 D) (w11 : sm ratR w1 l1 = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w1 u))
  (q : Q) (q0 : ratO.le ratR.zero q) (hq4 : ratO.le (cN ratR 4) (ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q))
  (k0 : Nat) (hD : k0 + k0 ≤ D) (hk0 : ratO.le (ratR.mul (cN ratR 14) (PolyCut.pw ratR q k0)) ratR.one)

include hx w11 w0 q0 hq4 hD hk0 in
theorem mu_pos : YMChain.Pos ratR ratO (mu1 w1 l1 θ) := by
  refine ⟨I_nn ratR ratO _ _ w0 _ (fun u => ?_), fun e => ?_⟩
  · cases s1b θ u.1 with
    | true => exact one_nn
    | false => exact ratO.le_refl _
  · have a := BallMass.ball_lo w1 l1 D hx w11 w0 θ q q0 hq4 k0 hD hk0
    rw [e] at a
    have z : ratR.mul (cN ratR 4) (ratR.mul (ratR.mul (cN ratR (k0 + k0 + 1)) (ratR.mul (cN ratR (k0 + k0 + 1)) (cN ratR (k0 + k0 + 1)))) (ratR.mul ratR.zero ratR.zero)) = ratR.zero := by
      generalize cN ratR (k0 + k0 + 1) = c
      generalize cN ratR 4 = d
      lib_ring
    rw [z] at a
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ a one_nn)

/-- the product of three numbers and (2 ρ)³ -/
def tri (M : Nat) (p : Q) : Q := ratR.mul (cN ratR (M + 3)) (ratR.mul p (ratR.mul (cN ratR (M + 2)) (ratR.mul p (ratR.mul (cN ratR (M + 1)) p))))

include hx w11 w0 q0 hq4 hD hk0 in
/-- **the sum over one link and the weight of the ball** -/
theorem ratio (ρ : Q) (ρ0 : YMChain.Pos ratR ratO ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (M : Nat) (hM : M ≤ D) (R : Q) (R0 : ratO.le ratR.zero R)
    (hR : ratO.le (ratR.mul (cN ratR 24) (ratR.mul (cN ratR (k0 + k0 + 1)) (ratR.mul (cN ratR (k0 + k0 + 1)) (cN ratR (k0 + k0 + 1))))) (ratR.mul (ratR.mul R R) (tri M (ratR.add ρ ρ)))) :
    ratO.le (Z1 ratR w1 l1 (fM ρ M)) (ratR.mul R (mu1 w1 l1 θ)) := by
  have m0 := mu_pos θ w1 l1 D hx w11 w0 q q0 hq4 k0 hD hk0
  have pp : YMChain.Pos ratR ratO (ratR.add ρ ρ) := BallMass.pos_up ρ _ ρ0 (of_cert ratR ratO _ _ _ ρ0.1 (by lib_ring))
  have pm := fun {x y : Q} (h : YMChain.Pos ratR ratO x) (h' : YMChain.Pos ratR ratO y) => B2Box.pos_mul ratR ratO x y h h'
  have tp : YMChain.Pos ratR ratO (tri M (ratR.add ρ ρ)) := pm (cn1 (M + 2)) (pm pp (pm (cn1 (M + 1)) (pm pp (pm (cn1 M) pp))))
  refine rtQ _ _ (ratO.mul_nonneg _ _ R0 m0.1) (R2a7Skip.cancel ratR ratO _ _ _ tp ?_)
  have a := LinkMass.z_up w1 l1 D hx w11 ρ ρ0.1 ρ2 M hM
  have b := BallMass.ball_lo w1 l1 D hx w11 w0 θ q q0 hq4 k0 hD hk0
  have mm := SphPos.sq0 (mu1 w1 l1 θ)
  have c := ratO.mul_le_mul_right _ _ _ hR mm
  have b6 := ExpProdTail.mul_le_l ratR ratO (cN ratR 6) (cn0 6) b
  refine ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) a) (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) b6) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_))))
  · unfold tri
    generalize Z1 ratR w1 l1 (fM ρ M) = z
    generalize cN ratR (M + 3) = x3
    generalize cN ratR (M + 2) = x2
    generalize cN ratR (M + 1) = x1
    generalize ratR.add ρ ρ = p
    lib_ring
  · generalize cN ratR 6 = x
    lib_ring
  · rw [show cN ratR 24 = ratR.mul (cN ratR 6) (cN ratR 4) from SU2CharExp.cN_mul ratR 6 4]
    generalize cN ratR 6 = x
    generalize cN ratR 4 = y
    generalize cN ratR (k0 + k0 + 1) = z
    generalize mu1 w1 l1 θ = μ
    lib_ring
  · generalize tri M (ratR.add ρ ρ) = x
    generalize mu1 w1 l1 θ = μ
    lib_ring
end

/-! ## the good values -/

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
  (M M' : Nat) (e1 β η' : Q) (hβ : ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ e1)) β) (h1 : ratO.le (PolyCut.pw ratR β M') η')
  (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')
variable (r : List (Nat × (Nat × Nat × Nat × Nat))) (hr : Pe n (m + j) r) (rn : r.length = n)
  (hs : ∀ h : Nat × Nat × Nat × Nat → Q, (∀ p, ratO.le ratR.zero (h p)) → ratO.le (sm ratR (fun q => h q.2) r) (sm ratR h P))
  (hE1 : dk 4 M ≤ E) (hE2 : dk (dk 4 M) n ≤ E)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (fun _ => true) L) (ct (rp (fun _ => true)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ (d + 1) + 1)) (ExpGain.ex (N + (d + 1) + (N + (d + 1))) c)) (ratR.mul (cN ratR (2 ^ (d + 1))) κ)) (κ0 : ratO.le ratR.zero κ)
variable (μ0 : YMChain.Pos ratR ratO (mu1 w1 l1 θ)) (R : Q) (hR : ratO.le (Z1 ratR w1 l1 (fM ρ M)) (ratR.mul R (mu1 w1 l1 θ)))

theorem ppos (x : Q) (h : YMChain.Pos ratR ratO x) : ∀ n, YMChain.Pos ratR ratO (PolyCut.pw ratR x n)
  | 0 => ⟨one_nn, HaarGenS.one_ne⟩
  | n + 1 => B2Box.pos_mul ratR ratO _ _ h (ppos x h n)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη ρ0 ρ2 hρ hβ h1 hd h2 hr rn hs hE1 hE2 θ0 o1 τ0 c0 hτ hc hκ κ0 μ0 hR in
/-- **the loss at the good values: the weight of the ball is gone** -/
theorem good (δ δ' : Q) (nδ' : ratO.le ratR.zero δ') (Z0 : ratO.le ratR.zero (Z1 ratR w1 l1 (fM ρ M)))
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)))) (ratR.mul δ' (ratR.mul δ (St v n j m s t a b L P N d w1 l1 k)))) :
    GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ)
      (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (cN ratR M') (PolyCut.pw ratR R n)) (kk ratR κ (k + k + 1)))) := fun x hx => by
  have g := gd_t (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k) δ x hx
  have q := VolLoss.vol_x v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' η η0 eη ρ ρ0 ρ2 hρ M M' e1 β η' hβ h1 hd h2 r hr hs hE1 (by rw [rn]; exact hE2)
    θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 δ' nδ' x (ratO.le_trans _ _ _ hS (ExpProdTail.mul_le_l ratR ratO δ' nδ' g))
  rw [mun_p, rn] at q
  have zr := PolyCut.pw_mo ratR ratO one_nn _ _ Z0 hR n
  rw [SmallVol.pw_mu] at zr
  have D0 : ratO.le ratR.zero (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x) := I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun y => I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun y' => TwistGap.sq0 ratR ratO _))
  have d1 := nn_add ratR ratO _ _ one_nn nδ'
  refine R2a7Skip.cancel ratR ratO _ _ _ (ppos _ μ0 n) (ratO.le_trans _ _ _ q ?_)
  have K0 := kk_nn ratR ratO κ κ0 (k + k + 1)
  have cert := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d1 d1) (ratO.mul_nonneg _ _ (cn0 M') (ratO.mul_nonneg _ _ K0 D0))) (to_sub ratR ratO _ _ zr)
  refine of_cert ratR ratO _ _ _ cert ?_
  generalize BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x = h
  generalize PolyCut.pw ratR R n = y1
  generalize PolyCut.pw ratR (mu1 w1 l1 θ) n = y2
  generalize PolyCut.pw ratR (Z1 ratR w1 l1 (fM ρ M)) n = y3
  generalize kk ratR κ (k + k + 1) = κ'
  generalize cN ratR M' = z
  lib_ring
end

/-! ## the slice of a box -/

section
variable (L : BoxKer.Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (a b : Q)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b (Lb L m) (Pb L m))) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b (Lb L m) (Pb L m) (N + (d + 1)) ≤ E) (hE' : (m + m + 3 + m) * (dgr a b (Lb L m) (Pb L m) (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb L m).length) (cN ratR (Pb L m).length))) ratR.one)
  (M M' : Nat) (e1 β η' : Q) (hβ : ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ e1)) β) (h1 : ratO.le (PolyCut.pw ratR β M') η')
  (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')
  (hE1 : dk 4 M ≤ E) (hE2 : dk (dk 4 M) (m + m) ≤ E)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (fun _ => true) (Lb L m)) (ct (rp (fun _ => true)) (Pb L m))) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ (d + 1) + 1)) (ExpGain.ex (N + (d + 1) + (N + (d + 1))) c)) (ratR.mul (cN ratR (2 ^ (d + 1))) κ)) (κ0 : ratO.le ratR.zero κ)
variable (μ0 : YMChain.Pos ratR ratO (mu1 w1 l1 θ)) (R : Q) (hR : ratO.le (Z1 ratR w1 l1 (fM ρ M)) (ratR.mul R (mu1 w1 l1 θ)))

include hV a0 b0 hN w0 w11 hq hE hE' η0 eη ρ0 ρ2 hρ hβ h1 hd h2 hE1 hE2 θ0 o1 τ0 c0 hτ hc hκ κ0 μ0 hR in
/-- **the loss of the slice of a box at the good values of the three holonomies** -/
theorem box (δ δ' : Q) (nδ' : ratO.le ratR.zero δ') (Z0 : ratO.le ratR.zero (Z1 ratR w1 l1 (fM ρ M)))
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul η' (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b (Lb L m) (Pb L m)) (Mx a b (Lb L m) (Pb L m)))) (k + k + 1))))
      (ratR.mul δ' (ratR.mul δ (St (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k)))) :
    GoodHol (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N (d + 1) w1 l1 k (gs (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N d w1 l1 k δ)
      (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) (ratR.mul (ratR.mul (cN ratR M') (PolyCut.pw ratR R (m + m))) (kk ratR κ (k + k + 1)))) :=
  good (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) (links L m hV) (closed L m hV) a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' η η0 eη ρ ρ0 ρ2 hρ M M' e1 β η' hβ h1 hd h2
    (BoxPeel.ls L m) (BoxPeel.pe L m hV) (BoxPeel.len L m hV) (fun h h0 => BoxPeel.sub L m h h0) hE1 hE2 θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 μ0 R hR δ δ' nδ' Z0 hS
end

end BoxGood

#print axioms BoxGood.mun_p
#print axioms BoxGood.ratio
#print axioms BoxGood.good
#print axioms BoxGood.box
