/-
  ym/CutEnd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7i): one end of the power of the slice kernel is moved
  with the small fields kept by the polynomial weight.
    pow_sc    a constant C in the weight comes out of the T-th power as C^T
    cut_end   **C^(2T) pow_{4ρ}(x, y)² ≤ κ^(T+1) pow_ρ(x, y g) pow_ρ(x, y g⁻¹)**, T = 2 k + 1, for a small displacement g of the links r,
              pow_ρ the powers of the slice kernel with the weight g_ρ = q(1 − ρ E) on the intermediate points and
              C = 1 − (M ε)^M', ε = 2 ρ |P| 20 θ²
  This is BlockMove.one_end for the small fields.  The constant κ^(T+1) depends on the number of moved links and of plaquettes at them, as
  there; the weight costs C^(2T), and goes from 4 ρ to ρ.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CutAvg
import ym.CutLift
import ym.GqMove
import ym.BlockMove

namespace CutEnd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss
open SliceEnd (mv0 mvT mv_two sm_cj ir)
open SlicePath (smb)
open BlockMove (off_mv off_cj)
open MoveLocal (Off ct rp)
open SU2Char (cN)
open LargeCut (ws)
open HolMove (kk)
open PolySg (gq gq_nn)
open GqPoly (dk gq_pn)

section
open YMChain
variable {R : Type} (K : DetChain.CRing R) {A : Type} (w : A → R) (l : List A) (V : A → A → R) (C : R) (g : A → R)

/-- **a constant in the weight** -/
theorem pow_sc : ∀ m x y, pow K (ws K w (fun z => K.mul C (g z))) V l m x y = K.mul (PolyCut.pw K C m) (pow K (ws K w g) V l m x y)
  | 0, x, y => (K.one_mul _).symm
  | m + 1, x, y => by
    show sm K (fun z => K.mul (K.mul (K.mul C (g z)) (w z)) (K.mul (V x z) (pow K (ws K w (fun z => K.mul C (g z))) V l m z y))) l =
      K.mul (K.mul C (PolyCut.pw K C m)) (sm K (fun z => K.mul (K.mul (g z) (w z)) (K.mul (V x z) (pow K (ws K w g) V l m z y))) l)
    rw [← sm_sc]
    refine sm_cg K _ _ (fun z => ?_) l
    rw [pow_sc m z y]
    generalize pow K (ws K w g) V l m z y = p
    generalize PolyCut.pw K C m = c
    generalize V x z = v
    generalize g z = a
    generalize w z = b
    lib_ring
end

/-- the factor of one step, 1 − (M ε)^M' with ε = 2 ρ |P| 20 θ² -/
def cc (P : List (Nat × Nat × Nat × Nat)) (ρ θ : Q) (M M' : Nat) : Q :=
  ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.mul (cN ratR M) (ratR.mul (ratR.add ρ ρ) (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul θ θ))))) M'))

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE' : n * (dgr a b L P (N + d) * 2) ≤ E)
variable (r : Nat → Bool) (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul (ratR.mul θ θ) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct r L) (ct (rp r) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one) (M M' : Nat)
  (hD : dk (dk 4 M) M' + (dgr a b L P (N + d) + dgr a b L P (N + d)) ≤ E) (hC : ratO.le ratR.zero (cc P ρ θ M M'))

include hL hP a0 b0 hN w0 w11 hq hE' θ0 τ0 c0 hτ hc hκ κ0 ρ0 hρ hD hC in
/-- **one end of the power of the cut slice kernel is moved** -/
theorem cut_end (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (x y : Cf ratR n) :
    ratO.le (ratR.mul (ratR.mul (PolyCut.pw ratR (cc P ρ θ M M') (k + k + 1)) (pow ratR (ws ratR (wn w1 n) (gq n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) M M')) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x y)) (ratR.mul (PolyCut.pw ratR (cc P ρ θ M M') (k + k + 1)) (pow ratR (ws ratR (wn w1 n) (gq n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) M M')) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x y)))
      (ratR.mul (kk ratR κ (k + k + 1)) (ratR.mul (pow ratR (ws ratR (wn w1 n) (gq n P ρ M M')) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x ((cfG ratR n).mu y g)) (pow ratR (ws ratR (wn w1 n) (gq n P ρ M M')) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (k + k + 1) x ((cfG ratR n).mu y ((cfG ratR n).iv g))))) := by
  have r2 := nn_add ratR ratO _ _ ρ0 ρ0
  have r4 := nn_add ratR ratO _ _ r2 r2
  have cP := SU2CharExp.cN_nn ratR ratO one_nn P.length
  have hρ' : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hρ) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ r2 ρ0) (nn_add ratR ratO _ _ cP cP))) ?_
    generalize cN ratR P.length = c
    lib_ring
  have G4 := gq_nn n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) r4 hρ M M'
  have G1 := gq_nn n P ρ ρ0 hρ' M M'
  have mvd : ∀ h i, TrunStep.Two n θ τ (SliceEnd.mv θ n (k + k + 1) (SliceTK.cj n v t h g) i) (SliceEnd.mv θ n (k + k + 1) (SliceTK.cj n v t h g) (i + 1)) := fun h i =>
    mv_two θ τ n _ hτ τ0 _ ((sm_cj θ n v t _ _).trans hs) i
  have p4 : PN (dk (dk 4 M) M') n (fun z => ratR.mul (cc P ρ θ M M') (gq n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) M M' z)) := pn_sc _ n _ _ (gq_pn n P _ M M')
  have X := CutLift.liftc ratR ratO (cfG ratR n) (wn w1 n) (ln l1 n) (Ve n a b L P (N + d)) (wn w1 v) (ln l1 v) (ga v n s t) (SliceTK.cj n v t) (SliceTK.tc n v s t) (SliceTK.ci n v t)
    rtQ IntBox.one_nn' (wn_nn w1 w0 n) (wn_nn w1 w0 v) (ve_nn n a b L P a0 b0 (N + d)) κ κ0
    (fun z => ratR.mul (cc P ρ θ M M') (gq n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) M M' z)) (gq n P ρ M M') (fun z => ratO.mul_nonneg _ _ hC (G4 z)) G1
    (CutAvg.ve_ri n a b L P (N + d) w1 l1 _ _ (gq_pn n P ρ M M') E hq hD) (k + k + 1)
    (CutAvg.avg n v s t a b L P (N + d) w1 l1 _ _ p4 E hq hD hL hP w11 hE' (fun h z => congrArg (ratR.mul (cc P ρ θ M M')) (CutAvg.gq_ga n v s t P hP _ M M' h z)) (k + k + 1))
    (CutAvg.avg n v s t a b L P (N + d) w1 l1 _ _ (gq_pn n P ρ M M') E hq hD hL hP w11 hE' (CutAvg.gq_ga n v s t P hP ρ M M') (k + k + 1))
    (cfG ratR n).on g (fun h i => SliceEnd.mv θ n (k + k + 1) (SliceTK.cj n v t h g) i) (fun h => mv0 θ n _ _) (fun h => by
      rw [Nat.zero_add]
      exact mvT θ n (k + k + 1) _)
    (fun h i z => GqMove.gq_move n P ρ ρ0 hρ M M' θ θ0 z _ (mvd h i).dg)
    (fun h i z => GqMove.gq_move n P ρ ρ0 hρ M M' θ θ0 z _ (fun l => by
      rw [vl_iv]
      exact FlatStep.dp_qc ratR ratO θ _ ((mvd h i).dg l)))
    (fun h i x' y' => MoveLocal.step n r a b L P a0 b0 N d hN θ τ c κ θ0 c0 hc hκ _ _ (mvd h i)
      (off_mv n r θ _ _ ((sm_cj θ n v t _ _).trans hs) (off_cj n v t r h g o) i) (off_mv n r θ _ _ ((sm_cj θ n v t _ _).trans hs) (off_cj n v t r h g o) (i + 1)) x' y') x y
  rw [(cfG ratR n).iv1, (cfG ratR n).mu1, pow_sc] at X
  exact X
end

end CutEnd

#print axioms CutEnd.pow_sc
#print axioms CutEnd.cut_end
