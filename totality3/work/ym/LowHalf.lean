/-
  ym/LowHalf — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17d): the trial function made from the kernel itself.
  Let K(y,y') = Σ_r N(y,r) N(y',r), N the kernel of half the time from the end point y to any configuration r in the middle.  For a function c of the middle let
  u(y) = Σ_r N(y,r) c(r).
    quad, nor   ⟨u, K u⟩ = Σ_r g(r)² and Σ u² = Σ_r g(r) c(r), where g(r) = Σ_y u(y) N(y,r)
    half        **if (Σ_y Σ_r N(y,r)²) Σ c² ≤ C Σ_y u(y)² then (Σ_y K(y,y)) Σ u² ≤ C ⟨u, K u⟩**
    HalfHol C   **the statement for the slice (OPEN)**: at every good x there is a function c of the middle with this property for the kernel of half the time
    tri, good   **HalfHol C gives LowTrial.TrHol with the same constant, and so HolMean.GoodHol with C²**
  Only half the time is used and only one inequality is asked for, in the mean over the end points: the end points over x see the middle, up to the factor C, through
  one function c.  In ym/GoodAve two comparisons with a product at all points were needed.  With a constant uniform in the box it is not proved; Band0 and T45 stay
  open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LowTrial
import ym.PowSym

namespace LowHalf

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open HolMean (GoodHol)
open HolLoss (Wp V0)
open FlatLoss (join V')

section
variable {A Y : Type} (w : A → Q) (l : List A) (w' : Y → Q) (l' : List Y) (w0 : ∀ z, ratO.le ratR.zero (w z)) (N : Y → A → Q) (c : A → Q)

/-- the trial function -/
def u (y : Y) : Q := I ratR w l (fun r => ratR.mul (N y r) (c r))
/-- its image in the middle -/
def g (r : A) : Q := I ratR w' l' (fun y => ratR.mul (u w l N c y) (N y r))
/-- the kernel of the whole time -/
def K (y y' : Y) : Q := I ratR w l (fun r => ratR.mul (N y r) (N y' r))

theorem nor : I ratR w' l' (fun y => ratR.mul (u w l N c y) (u w l N c y)) = I ratR w l (fun r => ratR.mul (g w l w' l' N c r) (c r)) := by
  refine Eq.trans (I_cg ratR w' l' _ (fun y => I ratR w l (fun r => ratR.mul (ratR.mul (u w l N c y) (N y r)) (c r))) (fun y => ?_)) ?_
  · refine Eq.trans (I_c ratR w l (u w l N c y) (fun r => ratR.mul (N y r) (c r))).symm (I_cg ratR w l _ _ (fun r => ?_))
    exact (ratR.mul_assoc _ _ _).symm
  · refine (FibLoss.sw ratR w' w l (fun y r => ratR.mul (ratR.mul (u w l N c y) (N y r)) (c r)) l').trans (I_cg ratR w l _ _ (fun r => ?_))
    refine Eq.trans (I_cg ratR w' l' _ (fun y => ratR.mul (c r) (ratR.mul (u w l N c y) (N y r))) (fun y => ratR.mul_comm _ _)) ((I_c ratR w' l' _ _).trans ?_)
    exact ratR.mul_comm _ _

theorem quad : I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u w l N c y) (u w l N c y')) (K w l N y y'))) =
    I ratR w l (fun r => ratR.mul (g w l w' l' N c r) (g w l w' l' N c r)) := by
  have a : ∀ y, I ratR w' l' (fun y' => ratR.mul (ratR.mul (u w l N c y) (u w l N c y')) (K w l N y y')) =
      I ratR w l (fun r => ratR.mul (ratR.mul (u w l N c y) (N y r)) (g w l w' l' N c r)) := fun y => by
    refine Eq.trans (I_cg ratR w' l' _ (fun y' => I ratR w l (fun r => ratR.mul (ratR.mul (u w l N c y) (N y r)) (ratR.mul (u w l N c y') (N y' r)))) (fun y' => ?_)) ?_
    · refine Eq.trans (I_c ratR w l (ratR.mul (u w l N c y) (u w l N c y')) (fun r => ratR.mul (N y r) (N y' r))).symm (I_cg ratR w l _ _ (fun r => ?_))
      generalize u w l N c y = p
      generalize u w l N c y' = q
      generalize N y r = s
      generalize N y' r = t
      lib_ring
    · refine (FibLoss.sw ratR w' w l (fun y' r => ratR.mul (ratR.mul (u w l N c y) (N y r)) (ratR.mul (u w l N c y') (N y' r))) l').trans (I_cg ratR w l _ _ (fun r => ?_))
      exact I_c ratR w' l' _ _
  refine (I_cg ratR w' l' _ _ a).trans ((FibLoss.sw ratR w' w l (fun y r => ratR.mul (ratR.mul (u w l N c y) (N y r)) (g w l w' l' N c r)) l').trans (I_cg ratR w l _ _ (fun r => ?_)))
  refine Eq.trans (I_cg ratR w' l' _ (fun y => ratR.mul (g w l w' l' N c r) (ratR.mul (u w l N c y) (N y r))) (fun y => ratR.mul_comm _ _)) ?_
  exact I_c ratR w' l' _ _

include w0 in
/-- **half the time is enough** -/
theorem half (C n S : Q) (C0 : ratO.le ratR.zero C) (hn : I ratR w l (fun r => ratR.mul (c r) (c r)) = n) (n0 : YMChain.Pos ratR ratO n)
    (hS : I ratR w' l' (fun y => ratR.mul (u w l N c y) (u w l N c y)) = S) (S0 : ratO.le ratR.zero S)
    (h : ratO.le (ratR.mul (I ratR w' l' (fun y => K w l N y y)) n) (ratR.mul C S)) :
    ratO.le (ratR.mul (I ratR w' l' (fun y => K w l N y y)) S)
      (ratR.mul C (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u w l N c y) (u w l N c y')) (K w l N y y'))))) := by
  have k := WedFin.cs w l w0 (g w l w' l' N c) c
  rw [← nor, hS, hn, ← quad] at k
  have i0 : ratO.le ratR.zero (invQ n) := (SphPos.inv_pos _ n0).1
  have ei : ratR.mul n (invQ n) = ratR.one := mul_invQ _ n0.2
  revert k h
  generalize I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u w l N c y) (u w l N c y')) (K w l N y y'))) = q
  generalize I ratR w' l' (fun y => K w l N y y) = t
  revert i0 ei
  generalize invQ n = i
  intro i0 ei h k
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ S0 (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ C0 (to_sub ratR ratO _ _ k)))) ?_
  have f : ratR.mul i (ratR.add (ratR.mul S (ratR.add (ratR.mul C S) (ratR.neg (ratR.mul t n)))) (ratR.mul C (ratR.add (ratR.mul q n) (ratR.neg (ratR.mul S S))))) =
      ratR.mul (ratR.mul n i) (ratR.add (ratR.mul C q) (ratR.neg (ratR.mul t S))) := by lib_ring
  rw [f, ei]
  exact (ratR.one_mul _).symm
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (gd : Cf ratR j → Bool)

/-- the point of the slice over x -/
def pt (x : Cf ratR j) (y : Cf ratR n) : Cf ratR (n + j + m) := join (n + j) m (cfG ratR m).on (join n j x y)
/-- half the time, from the point y over x -/
def Nx (x : Cf ratR j) (y : Cf ratR n) (z : Cf ratR (n + j + m)) : Q :=
  pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k (pt n j m x y) z

/-- **one function of the middle for half the time (open)** -/
def HalfHol (C : Q) : Prop := ∀ x, gd x = true → ∃ (c : Cf ratR (n + j + m) → Q) (e S : Q),
  I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun r => ratR.mul (c r) (c r)) = e ∧ YMChain.Pos ratR ratO e ∧
  I ratR (wn w1 n) (ln l1 n) (fun y => ratR.mul (u (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) c y)
    (u (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) c y)) = S ∧ YMChain.Pos ratR ratO S ∧
  ratO.le (ratR.mul (I ratR (wn w1 n) (ln l1 n) (fun y => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun r => ratR.mul (Nx v n j m s t a b L P N d w1 l1 k x y r)
    (Nx v n j m s t a b L P N d w1 l1 k x y r)))) e) (ratR.mul C S)

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)

include hL hP a0 b0 w0 w11 hq hE hE' in
theorem tri (C : Q) (C0 : ratO.le ratR.zero C) (H : HalfHol v n j m s t a b L P N d w1 l1 k gd C) : LowTrial.TrHol v n j m s t a b L P N d w1 l1 k gd C := fun x hx => by
  obtain ⟨c, e, S, he, e0, hS, S0, h⟩ := H x hx
  have sW : ∀ p q, pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k p q =
      pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) k q p :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hq hE hE' k).1
  have r := half (wn w1 (n + j + m)) (ln l1 (n + j + m)) (wn w1 n) (ln l1 n) (wn_nn w1 w0 _) (Nx v n j m s t a b L P N d w1 l1 k x) c C e S C0 he e0 hS S0.1 h
  have ek : ∀ y y', K (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) y y' = LowTrial.Kx v n j m s t a b L P N d w1 l1 k x y y' := fun y y' => by
    refine Eq.trans ?_ (PowSym.sg ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) k k (pt n j m x y) (pt n j m x y')).symm
    refine I_cg ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) _ _ (fun z => ?_)
    exact congrArg (fun q => ratR.mul (Nx v n j m s t a b L P N d w1 l1 k x y z) q) (sW _ _)
  refine ⟨u (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) c, S, hS, S0, ?_⟩
  have e1 := I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y => ek y y)
  have e2 := I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y => I_cg ratR (wn w1 n) (ln l1 n) _ _ (fun y' =>
    congrArg (fun q => ratR.mul (ratR.mul (u (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) c y) (u (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Nx v n j m s t a b L P N d w1 l1 k x) c y')) q) (ek y y')))
  rw [e1, e2] at r
  exact r

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **the loss at the good values from half the time** -/
theorem good (C : Q) (C0 : ratO.le ratR.zero C) (H : HalfHol v n j m s t a b L P N d w1 l1 k gd C) : GoodHol v n j m s t a b L P N d w1 l1 k gd (ratR.mul C C) :=
  LowTrial.good v n j m s t a b L P N d w1 l1 k gd a0 b0 w0 C (tri v n j m s t a b L P N d w1 l1 k gd hL hP a0 b0 w0 w11 E hq hE hE' C C0 H)
end

end LowHalf
#print axioms LowHalf.nor
#print axioms LowHalf.quad
#print axioms LowHalf.half
#print axioms LowHalf.tri
#print axioms LowHalf.good
