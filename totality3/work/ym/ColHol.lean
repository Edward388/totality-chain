/-
  ym/ColHol — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17h): the exchange with one path fixed, for the paths of the slice.
    ko        the kernel of the block at x is the sum over the paths of the slice (ym/SwapHol) between two points over x
    SwCol     **the statement (OPEN)**: at every good x there is an end point y₀ for which the exchange ColSwap.ColMean holds
    one       **SwCol κ d ε with 1 ≤ C κ (1 − (d + ε)) gives LowCol.OneCol C**
    good      and so HolMean.GoodHol with the constant C²
  The holonomies of the slices between are not fixed: they are part of the paths.  SwCol with constants uniform in the box is not proved; Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LowCol
import ym.ColSwap
import ym.SwapHol

namespace ColHol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open HolMean (GoodHol)
open SwapHol (Pa pw pl pv ps pw_nn Px pj)
open LowCol (Ko OneCol)

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (gd : Cf ratR j → Bool)

/-- the sum over the paths of the slice -/
def Hx (x : Cf ratR j) (y y' : Cf ratR n) : Q :=
  FibSwap.hh ratR (pw ratR (wn w1 (n + j + m)) (k + k + 1)) (pl (ln l1 (n + j + m)) (k + k + 1)) (Px v n j m s t a b L P N d w1 l1 k x) y y'

/-- **the exchange with one path fixed at the good values (open)** -/
def SwCol (κ d' ε : Q) : Prop := ∀ x, gd x = true → ∃ y0 : Cf ratR n, YMChain.Pos ratR ratO (Hx v n j m s t a b L P N d w1 l1 k x y0 y0) ∧
  YMChain.Pos ratR ratO (I ratR (wn w1 n) (ln l1 n) (fun y => ratR.mul (Hx v n j m s t a b L P N d w1 l1 k x y y0) (Hx v n j m s t a b L P N d w1 l1 k x y y0))) ∧
  ColSwap.ColMean ratR ratO (wn w1 n) (ln l1 n) (pw ratR (wn w1 (n + j + m)) (k + k + 1)) (pl (ln l1 (n + j + m)) (k + k + 1)) (Px v n j m s t a b L P N d w1 l1 k x) y0 κ d' ε

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)

include hL hP a0 b0 w0 w11 hq hE hE' in
theorem ko (x : Cf ratR j) (y y' : Cf ratR n) : Ko v n j m s t a b L P N d w1 l1 k x y y' = Hx v n j m s t a b L P N d w1 l1 k x y y' := by
  have sW : ∀ p q, pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k p q =
      pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k q p :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hq hE hE' k).1
  refine Eq.trans ?_ ((PowSym.sg ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) k k (pj n j m x y) (pj n j m x y')).symm.trans
    (ps ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) _ (k + k + 1) _ _))
  refine I_cg ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) _ _ (fun z => ?_)
  exact congrArg (fun q => ratR.mul (LowHalf.Nx v n j m s t a b L P N d w1 l1 k x y z) q) (sW _ _)

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **one fixed end point from the mean of the exchange** -/
theorem one (κ d' ε C : Q) (k0 : ratO.le ratR.zero κ) (C0 : ratO.le ratR.zero C)
    (hC : ratO.le ratR.one (ratR.mul C (ratR.mul κ (ratR.add ratR.one (ratR.neg (ratR.add d' ε)))))) (H : SwCol v n j m s t a b L P N d w1 l1 k gd κ d' ε) :
    OneCol v n j m s t a b L P N d w1 l1 k gd C := fun x hx => by
  obtain ⟨y0, p0, S0, h⟩ := H x hx
  have eK := ko v n j m s t a b L P N d w1 l1 k hL hP a0 b0 w0 w11 E hq hE hE' x
  have sK : ∀ y y', Ko v n j m s t a b L P N d w1 l1 k x y y' = Ko v n j m s t a b L P N d w1 l1 k x y' y := fun y y' =>
    I_cg ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) _ _ (fun z => ratR.mul_comm _ _)
  have sh : ∀ y y', Hx v n j m s t a b L P N d w1 l1 k x y y' = Hx v n j m s t a b L P N d w1 l1 k x y' y := fun y y' => by
    rw [← eK, ← eK]
    exact sK y y'
  have V0 : ∀ p q, ratO.le ratR.zero (Wt (n + j + m) v s t a b L P (N + d) w1 l1 p q) := EndHop.wt_nn (n + j + m) v s t a b L P a0 b0 N d w1 l1 w0
  have v0 : ∀ (i : Nat) p q z, ratO.le ratR.zero (pv ratR (Wt (n + j + m) v s t a b L P (N + d) w1 l1) i p q z) := fun i => by
    induction i with
    | zero => exact fun p q _ => V0 p q
    | succ i ih => exact fun p q z => ratO.mul_nonneg _ _ (V0 p z.1) (ih z.1 q z.2)
  have r := ColSwap.col ratR ratO (wn w1 n) (ln l1 n) _ _ (wn_nn w1 w0 n) (pw_nn ratR ratO _ (GaussPos.one_nn ratR ratO) (wn_nn w1 w0 _) (k + k + 1))
    (Px v n j m s t a b L P N d w1 l1 k x) y0 sh (fun y y' z => v0 _ _ _ z) κ d' ε C k0 C0 hC h
  refine ⟨y0, _, _, eK y0 y0, p0, I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y => congrArg (fun q => ratR.mul q q) (eK y y0)), S0, ?_⟩
  rw [I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y => eK y y)]
  exact r

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **the loss at the good values** -/
theorem good (κ d' ε C : Q) (k0 : ratO.le ratR.zero κ) (C0 : ratO.le ratR.zero C)
    (hC : ratO.le ratR.one (ratR.mul C (ratR.mul κ (ratR.add ratR.one (ratR.neg (ratR.add d' ε)))))) (H : SwCol v n j m s t a b L P N d w1 l1 k gd κ d' ε) :
    GoodHol v n j m s t a b L P N d w1 l1 k gd (ratR.mul C C) :=
  LowCol.good v n j m s t a b L P N d w1 l1 k gd hL hP a0 b0 w0 w11 E hq hE hE' C C0
    (one v n j m s t a b L P N d w1 l1 k gd hL hP a0 b0 w0 w11 E hq hE hE' κ d' ε C k0 C0 hC H)
end

end ColHol
#print axioms ColHol.ko
#print axioms ColHol.one
#print axioms ColHol.good
