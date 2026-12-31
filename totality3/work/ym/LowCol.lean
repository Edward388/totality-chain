/-
  ym/LowCol — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17e): the loss of a block from one fixed end point.
  In ym/LowHalf let the function of the middle be the column from one point y₀ over x.  Then u(y) = K(y,y₀) and Σ c² = K(y₀,y₀).
    OneCol C   **the statement for the slice (OPEN)**: at every good x there is a point y₀ with K(y₀,y₀) Σ_y K(y,y) ≤ C Σ_y K(y,y₀)²
    hal, good  **OneCol C gives LowHalf.HalfHol C and so HolMean.GoodHol with C²**
    mean       OneCol C follows from K(y,y) K(y₀,y₀) ≤ G(y) K(y,y₀)² and Σ_y G(y) K(y,y₀)² ≤ C Σ_y K(y,y₀)²
  The logarithm of K(y,y) K(y₀,y₀) / K(y,y₀)² is the double difference of log K in its two ends, so everything which belongs to one end only, in particular the energy of
  the volume, cancels.  For a Gaussian mode K(y,y') = exp(−a (y² + y'²)/2 + b y y') with y₀ = 0 it is b y² and the constant is (a/(a − b))^(1/2), by hand.  A bound uniform in the box
  is not proved for the slice; Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LowHalf

namespace LowCol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open HolMean (GoodHol)
open LowHalf (Nx HalfHol)

/-- the mean of the double difference -/
theorem mean {Y : Type} (w' : Y → Q) (l' : List Y) (w0' : ∀ y, ratO.le ratR.zero (w' y)) (d f G : Y → Q) (k C : Q)
    (h : ∀ y, ratO.le (ratR.mul (d y) k) (ratR.mul (G y) (ratR.mul (f y) (f y))))
    (hG : ratO.le (I ratR w' l' (fun y => ratR.mul (G y) (ratR.mul (f y) (f y)))) (ratR.mul C (I ratR w' l' (fun y => ratR.mul (f y) (f y))))) :
    ratO.le (ratR.mul (I ratR w' l' d) k) (ratR.mul C (I ratR w' l' (fun y => ratR.mul (f y) (f y)))) := by
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ (I_mo ratR ratO w' l' w0' _ _ h) hG)
  refine (ratR.mul_comm _ _).trans ((I_c ratR w' l' k d).symm.trans (I_cg ratR w' l' _ _ (fun y => ?_)))
  exact ratR.mul_comm _ _

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (gd : Cf ratR j → Bool)

/-- the kernel of the block at x, as two halves -/
def Ko (x : Cf ratR j) (y y' : Cf ratR n) : Q := LowHalf.K (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) y y'

/-- **one fixed end point (open)** -/
def OneCol (C : Q) : Prop := ∀ x, gd x = true → ∃ (y0 : Cf ratR n) (e S : Q), Ko v n j m s t a b L P N d w1 l1 k x y0 y0 = e ∧ YMChain.Pos ratR ratO e ∧
  I ratR (wn w1 n) (ln l1 n) (fun y => ratR.mul (Ko v n j m s t a b L P N d w1 l1 k x y y0) (Ko v n j m s t a b L P N d w1 l1 k x y y0)) = S ∧ YMChain.Pos ratR ratO S ∧
  ratO.le (ratR.mul (I ratR (wn w1 n) (ln l1 n) (fun y => Ko v n j m s t a b L P N d w1 l1 k x y y)) e) (ratR.mul C S)

theorem hal (C : Q) (H : OneCol v n j m s t a b L P N d w1 l1 k gd C) : HalfHol v n j m s t a b L P N d w1 l1 k gd C := fun x hx => by
  obtain ⟨y0, e, S, he, e0, hS, S0, h⟩ := H x hx
  exact ⟨Nx v n j m s t a b L P N d w1 l1 k x y0, e, S, he, e0, hS, S0, h⟩

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **the loss at the good values from one fixed end point** -/
theorem good (C : Q) (C0 : ratO.le ratR.zero C) (H : OneCol v n j m s t a b L P N d w1 l1 k gd C) : GoodHol v n j m s t a b L P N d w1 l1 k gd (ratR.mul C C) :=
  LowHalf.good v n j m s t a b L P N d w1 l1 k gd hL hP a0 b0 w0 w11 E hq hE hE' C C0 (hal v n j m s t a b L P N d w1 l1 k gd C H)
end

end LowCol
#print axioms LowCol.mean
#print axioms LowCol.hal
#print axioms LowCol.good
