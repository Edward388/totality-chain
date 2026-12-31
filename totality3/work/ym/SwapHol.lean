/-
  ym/SwapHol — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16y): the loss at a good value of the holonomies from the mean of the exchange.
    ps        **the power of a kernel is a sum over the paths between**, over any finite weighted set
    SwHol     **the statement (OPEN)**: at every good x the exchange FibSwap.SwMean holds for the paths of the slice which start and end over x
    good      **SwHol κ d ε with 1 ≤ C₀ κ (1 − (d + ε)) gives HolMean.GoodHol with the constant C₀**
  Both ends of the paths have the tree links 1 and the closing links x; the slices between are any configurations.  With ym/NearPick and ym/NearNum the loss of the
  slice is then bounded under their conditions.  By hand the mean of the exchange for Gaussian modes (FibSwap.cheb) is bounded uniformly in the box if the time is
  of the order of the side; for the slice nothing of this is proved here.  Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FibSwap
import ym.HolSup

namespace SwapHol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open SU2Char (cN)
open FlatLoss (join V')
open HolLoss (Wp V0)
open HolMean (GoodHol)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R)

/-- what lies between: n points -/
def Pa (A : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => A × Pa A n
def pw : (n : Nat) → Pa A n → R
  | 0, _ => K.one
  | n + 1, z => K.mul (w z.1) (pw n z.2)
def pl : (n : Nat) → List (Pa A n)
  | 0 => [()]
  | n + 1 => px (pl n) l
/-- the weight of a path -/
def pv : (n : Nat) → A → A → Pa A n → R
  | 0, x, y, _ => V x y
  | n + 1, x, y, z => K.mul (V x z.1) (pv n z.1 y z.2)

theorem ps : ∀ (n : Nat) (x y : A), pow K w V l n x y = I K (pw K w n) (pl l n) (pv K V n x y)
  | 0, x, y => by
    show V x y = K.add (K.mul K.one (V x y)) K.zero
    lib_ring
  | n + 1, x, y => by
    refine Eq.trans ?_ (I_pr K w l (pw K w n) (pl l n) (pv K V (n + 1) x y)).symm
    show I K w l (fun z => K.mul (V x z) (pow K w V l n z y)) = _
    refine I_cg K w l _ _ (fun z => ?_)
    rw [ps n z y]
    exact (I_c K (pw K w n) (pl l n) (V x z) (pv K V n z y)).symm

include O in
theorem pw_nn (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) : ∀ n z, O.le K.zero (pw K w n z)
  | 0, _ => h1
  | n + 1, z => O.mul_nonneg _ _ (w0 z.1) (pw_nn h1 w0 n z.2)
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (gd : Cf ratR j → Bool)

/-- the point of the slice over x -/
def pj (x : Cf ratR j) (y : Cf ratR n) : Cf ratR (n + j + m) := join (n + j) m (cfG ratR m).on (join n j x y)

/-- the weight of a path of the slice from y to y', both over x -/
def Px (x : Cf ratR j) (y y' : Cf ratR n) : Pa (Cf ratR (n + j + m)) (k + k + 1) → Q :=
  pv ratR (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (k + k + 1) (pj n j m x y) (pj n j m x y')

/-- **the exchange in the mean at the good values (open)** -/
def SwHol (κ d' ε : Q) : Prop := ∀ x, gd x = true →
  FibSwap.SwMean ratR ratO (wn w1 n) (ln l1 n) (pw ratR (wn w1 (n + j + m)) (k + k + 1)) (pl (ln l1 (n + j + m)) (k + k + 1)) (Px v n j m s t a b L P N d w1 l1 k x) κ d' ε

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **the loss at the good values from the mean of the exchange** -/
theorem good (κ d' ε C0 : Q) (k0 : ratO.le ratR.zero κ) (c0 : ratO.le ratR.zero C0) (hC : ratO.le ratR.one (ratR.mul C0 (ratR.mul κ (ratR.add ratR.one (ratR.neg (ratR.add d' ε))))))
    (H : SwHol v n j m s t a b L P N d w1 l1 k gd κ d' ε) : GoodHol v n j m s t a b L P N d w1 l1 k gd C0 := fun x hx => by
  have sW : ∀ x y, Wp v n j m s t a b L P (N + d) w1 l1 k x y = Wp v n j m s t a b L P (N + d) w1 l1 k y x :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hq hE hE' (k + k + 1)).1
  have e : ∀ y y', FibSwap.hh ratR (pw ratR (wn w1 (n + j + m)) (k + k + 1)) (pl (ln l1 (n + j + m)) (k + k + 1)) (Px v n j m s t a b L P N d w1 l1 k x) y y' =
      Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y') := fun y y' => (ps ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) _ (k + k + 1) _ _).symm
  have r := FibSwap.loss ratR ratO (wn w1 n) (ln l1 n) _ _ (wn_nn w1 w0 n) (pw_nn ratR ratO _ (GaussPos.one_nn ratR ratO) (wn_nn w1 w0 _) (k + k + 1)) (Px v n j m s t a b L P N d w1 l1 k x)
    (fun y y' => by rw [e, e]; exact sW _ _) κ d' ε k0 (H x hx)
  have e1 := I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y => e y y)
  have e2 := I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y => I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y' => congrArg (fun z => ratR.mul z z) (e y y')))
  rw [e1, e2] at r
  show ratO.le (ratR.mul (I ratR (wn w1 n) (ln l1 n) (fun y => Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y))) (I ratR (wn w1 n) (ln l1 n) (fun y => Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y))))
    (ratR.mul C0 (I ratR (wn w1 n) (ln l1 n) (fun y => I ratR (wn w1 n) (ln l1 n) (fun y' => ratR.mul (Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y')) (Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y'))))))
  revert r
  generalize I ratR (wn w1 n) (ln l1 n) (fun y => Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y)) = T
  generalize I ratR (wn w1 n) (ln l1 n) (fun y => I ratR (wn w1 n) (ln l1 n) (fun y' => ratR.mul (Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y')) (Wp v n j m s t a b L P (N + d) w1 l1 k (pj n j m x y) (pj n j m x y')))) = D
  intro r
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ r)) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hC) (SphPos.sq0 T))) ?_
  generalize ratR.mul κ (ratR.add ratR.one (ratR.neg (ratR.add d' ε))) = z
  lib_ring
end

end SwapHol
#print axioms SwapHol.ps
#print axioms SwapHol.pw_nn
#print axioms SwapHol.good
