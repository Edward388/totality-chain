/-
  ym/GoodTr — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47k): the good values of the holonomies are those with a trace
  of at least δ times the average.
  t(x) is the trace of the block at x, S = Σ_x t(x) the whole trace (the weights have sum 1).
    free        the values with t(x) < δ S carry at most δ S: ym/HolMean.BadTr holds without any condition
    SmallGood   t_s(x)² ≤ c D_s(x) for the small fields at the good values: **open**
    slice       **the loss of the slice from SmallGood**, if (1 + δ') T 2^(−d) K₀^T ≤ δ' δ S: one inequality between numbers, with S only
  So the values of the holonomies which do not commute need no estimate of their own.  A lower bound of S is not proved here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HolMean
import ym.SliceCut

namespace GoodTr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open TwistGap hiding cs
open CellMean (pk)
open BoxLoss (Cw)
open HolLoss (Wp)
open HolMove (kk)
open HolMean (gg GoodHol BadTr)
open GaugeFix (Tree)
open TrunStep SliceLoss
open SU2Char (cN)

/-- the values with at least δ times the average -/
def gd {A : Type} (w : A → Q) (l : List A) (f : A → Q) (δ : Q) (x : A) : Bool := LibIVTRoot.sgnQ (ratR.add (f x) (ratR.neg (ratR.mul δ (I ratR w l f))))

theorem gd_t {A : Type} (w : A → Q) (l : List A) (f : A → Q) (δ : Q) (x : A) (h : gd w l f δ x = true) : ratO.le (ratR.mul δ (I ratR w l f)) (f x) :=
  of_cert ratR ratO _ _ _ (of_nn _ (LibIVTRoot.sgnQ_t _ h)) rfl

/-- **the values below δ times the average carry at most the part δ** -/
theorem free {A : Type} (w : A → Q) (l : List A) (w0 : ∀ x, ratO.le ratR.zero (w x)) (w1 : sm ratR w l = ratR.one) (f : A → Q) (f0 : ∀ x, ratO.le ratR.zero (f x))
    (δ : Q) (δ0 : ratO.le ratR.zero δ) :
    ratO.le (I ratR w l (fun x => ratR.mul (ratR.add ratR.one (ratR.neg (gg (gd w l f δ) x))) (f x))) (ratR.mul δ (I ratR w l f)) :=
  SliceEnd.av_le w l w1 w0 _ _ (fun x => by
    unfold gg
    cases e : gd w l f δ x with
    | true =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ δ0 (I_nn ratR ratO w l w0 f f0))
      show ratR.mul (ratR.add ratR.one (ratR.neg ratR.one)) _ = _
      lib_ring
    | false =>
      have h := of_nn _ (LibIVTRoot.sgnQ_f _ e)
      refine of_cert ratR ratO _ _ _ h ?_
      show ratR.add _ (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg ratR.zero)) _)) = _
      lib_ring)

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)

/-- the trace of the block at x -/
def tx (x : Cf ratR j) : Q := BlockFib.tb v n j m s t a b L P N (d + 1) w1 l1 k x
/-- the whole trace -/
def St : Q := I ratR (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k)
/-- the good values -/
def gs (δ : Q) : Cf ratR j → Bool := gd (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k) δ
/-- **the loss of the small fields at the good values (open)** -/
def SmallGood (δ c : Q) : Prop := ∀ x, gs v n j m s t a b L P N d w1 l1 k δ x = true →
  ratO.le (ratR.mul (SliceCut.ts v n j m s t a b L P N d w1 l1 k x) (SliceCut.ts v n j m s t a b L P N d w1 l1 k x)) (ratR.mul c (SliceCut.ds v n j m s t a b L P N d w1 l1 k x))

section
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)

include a0 b0 w0 in
theorem tx_nn (x : Cf ratR j) : ratO.le ratR.zero (tx v n j m s t a b L P N d w1 l1 k x) :=
  have W00 : ∀ p, ratO.le ratR.zero (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p) := fun p => pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 (N + (d + 1)) _ _)) (k + k + 1) p p
  I_nn ratR ratO _ _ (wn_nn w1 w0 n) _ (fun _ => W00 _)

include a0 b0 w0 w11 in
/-- the bad values carry at most the part δ -/
theorem bad (δ : Q) (δ0 : ratO.le ratR.zero δ) : BadTr v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ) δ := by
  unfold BadTr HolMean.Bad gs
  exact free (wn w1 j) (ln l1 j) (wn_nn w1 w0 j) (wn_one w1 l1 w11 j) (tx v n j m s t a b L P N d w1 l1 k) (tx_nn v n j m s t a b L P N d w1 l1 k a0 b0 w0) δ δ0

variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one) (δ : Q)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη in
/-- **the loss at the good values from that of the small fields** -/
theorem good (c δ' : Q) (nc : ratO.le ratR.zero c) (nδ' : ratO.le ratR.zero δ') (G : SmallGood v n j m s t a b L P N d w1 l1 k δ c)
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)))))
      (ratR.mul δ' (ratR.mul δ (St v n j m s t a b L P N d w1 l1 k)))) :
    GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ) (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) := fun x hx' =>
  SliceCut.at_x v n j m s t a b L P hL hP a0 b0 N d hN w1 l1 w0 w11 E hq k hE hE' η η0 eη c δ' nc nδ' x (G x hx')
    (ratO.le_trans _ _ _ hS (ExpProdTail.mul_le_l ratR ratO δ' nδ' (gd_t (wn w1 j) (ln l1 j) (tx v n j m s t a b L P N d w1 l1 k) δ x hx')))
end

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
variable (lam e Q' M : Nat) (hE : M + 11 + 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
  (hlam : ratO.le (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (SemiConv.pw ratR BlockPick.tw lam))
  (he : lam * (k + k + 1 + 1 + (k + k + 1 + 1)) ≤ 2 ^ e) (he1 : 2 ≤ 2 ^ e) (hd : 8 * ((k + k + 1 + 1) * 2 ^ e) ≤ 2 ^ (d + 1)) (hQ1 : 0 < Q')
  (hQ : ratO.le (ratR.mul (cN ratR (16 * ((k + k + 1 + 1) * 2 ^ e))) (BlockPick.Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P))) (cN ratR (Q' * Q')))
  (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
  (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) j)) δ) ratR.one)

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD T hlam he he1 hd hQ1 hQ hM η0 eη δ0 hδ in
/-- **the loss of the slice from the loss of the small fields at the good values** -/
theorem slice (c δ' : Q) (nc : ratO.le ratR.zero c) (nδ' : ratO.le ratR.zero δ') (hC : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c)) (G : SmallGood v n j m s t a b L P N d w1 l1 k δ c)
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)))))
      (ratR.mul δ' (ratR.mul δ (St v n j m s t a b L P N d w1 l1 k)))) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw)) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw))) (pk (Cw M) j))
        (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
          ratR.mul (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q))))) :=
  HolMean.slice v n j m s t a b L P N (d + 1) w1 l1 k (gs v n j m s t a b L P N d w1 l1 k δ) hL hP a0 b0 hN w0 w11 E D hq hx lam e Q' M hE hE' hD T hlam he he1 (Nat.zero_lt_succ d) hd hQ1 hQ hM δ δ0 hδ _ hC
    (good v n j m s t a b L P N d w1 l1 k hL hP a0 b0 hN w0 w11 E (fun f hf => hq f (pd_le E D (Nat.le_trans (by lib_nat_le) hD) f hf)) (Nat.le_trans (Nat.le_add_left _ _) hE) hE' η η0 eη δ c δ' nc nδ' G hS)
    (bad v n j m s t a b L P N d w1 l1 k a0 b0 w0 w11 δ δ0)
end

end GoodTr

#print axioms GoodTr.gd_t
#print axioms GoodTr.free
#print axioms GoodTr.bad
#print axioms GoodTr.good
#print axioms GoodTr.slice
