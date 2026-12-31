/-
  ym/LowTrial — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17b): the losses from trial functions, with no pointwise comparison.
  A point is a pair (b, y), b the low modes and y the rest; h(b,y; b',y') is the kernel, of any sign.  For trial functions u(b, ·) let s(b) = Σ_y u(b,y)², v(b) s(b) = 1 and
  G(b,b') = Σ_y Σ_y' u(b,y) u(b',y') h(b,y; b',y').
    cell   G(b,b')² ≤ s(b) s(b') Σ_y Σ_y' h(b,y; b',y')²   (Cauchy and Schwarz)
    low    Σ Σ v(b) v(b') G(b,b')² ≤ Σ Σ h²
    loss   **if t ≤ C Σ_b v(b) G(b,b) and (Σ_b v(b) G(b,b))² ≤ C' Σ Σ v(b) v(b') G(b,b')² then t² ≤ C² C' Σ Σ h²**
  So ym/LowSwap needs no lower bound of h at all points: the first hypothesis asks that at given low modes the trace of the block is at most C times its value on one
  trial function, the second is the loss of the kernel G of the low modes alone.
    TrHol C   **the statement for the slice without low modes (OPEN)**: at every good x there is a trial function u with t(x) Σ u² ≤ C Σ Σ u u' W^T
    good      **TrHol C gives HolMean.GoodHol with the constant C²**
  By hand: the trace of a block over its largest eigenvalue is at most t²/D, so GoodHol with C₀ gives a trial function with C = C₀ up to an arbitrarily small error, and
  the two statements are the same up to a square.  Neither is proved with a constant uniform in the box; Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HolSup
import ym.WedFin
import ym.TwGroup

namespace LowTrial

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open HolMean (GoodHol)
open HolLoss (Wp V0)
open FlatLoss (V')

section
variable {B Y : Type} (w : B → Q) (l : List B) (w' : Y → Q) (l' : List Y) (w0 : ∀ b, ratO.le ratR.zero (w b)) (w0' : ∀ y, ratO.le ratR.zero (w' y))
  (h : B → Y → B → Y → Q) (u : B → Y → Q)

/-- the norm of the trial function -/
def s (b : B) : Q := I ratR w' l' (fun y => ratR.mul (u b y) (u b y))
/-- the kernel between two trial functions -/
def G (b b' : B) : Q := I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u b y) (u b' y')) (h b y b' y')))
/-- the squares of a block -/
def d (b b' : B) : Q := I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (h b y b' y') (h b y b' y')))

include w0' in
theorem cell (b b' : B) : ratO.le (ratR.mul (G w' l' h u b b') (G w' l' h u b b')) (ratR.mul (ratR.mul (s w' l' u b) (s w' l' u b')) (d w' l' h b b')) := by
  have c := WedFin.cs (ww ratR w' w') (px l' l') (fun p => ratO.mul_nonneg _ _ (w0' p.1) (w0' p.2)) (fun p : Y × Y => ratR.mul (u b p.1) (u b' p.2)) (fun p : Y × Y => h b p.1 b' p.2)
  rw [I_pr, I_pr, I_pr] at c
  have e : I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u b y) (u b' y')) (ratR.mul (u b y) (u b' y')))) = ratR.mul (s w' l' u b) (s w' l' u b') := by
    have a : ∀ y, I ratR w' l' (fun y' => ratR.mul (ratR.mul (u b y) (u b' y')) (ratR.mul (u b y) (u b' y'))) = ratR.mul (s w' l' u b') (ratR.mul (u b y) (u b y)) := fun y => by
      refine Eq.trans (I_cg ratR w' l' _ (fun y' => ratR.mul (ratR.mul (u b y) (u b y)) (ratR.mul (u b' y') (u b' y'))) (fun y' => ?_)) ((I_c ratR w' l' _ _).trans (ratR.mul_comm _ _))
      show ratR.mul (ratR.mul (u b y) (u b' y')) (ratR.mul (u b y) (u b' y')) = ratR.mul (ratR.mul (u b y) (u b y)) (ratR.mul (u b' y') (u b' y'))
      generalize u b y = p
      generalize u b' y' = r
      lib_ring
    rw [I_cg ratR w' l' _ _ a, I_c]
    exact ratR.mul_comm _ _
  have c' : ratO.le (ratR.mul (G w' l' h u b b') (G w' l' h u b b')) (ratR.mul (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u b y) (u b' y')) (ratR.mul (u b y) (u b' y'))))) (d w' l' h b b')) := c
  rw [e] at c'
  exact c'

variable (v : B → Q) (v0 : ∀ b, ratO.le ratR.zero (v b)) (hv : ∀ b, ratR.mul (v b) (s w' l' u b) = ratR.one)

/-- the trace of the kernel of the low modes -/
def tG : Q := I ratR w l (fun b => ratR.mul (v b) (G w' l' h u b b))
/-- the sum of its squares -/
def dG : Q := I ratR w l (fun b => I ratR w l (fun b' => ratR.mul (ratR.mul (v b) (v b')) (ratR.mul (G w' l' h u b b') (G w' l' h u b b'))))
/-- the sum of all squares -/
def D : Q := I ratR w l (fun b => I ratR w l (fun b' => d w' l' h b b'))

include w0 w0' v0 hv in
theorem low : ratO.le (dG w l w' l' h u v) (D w l w' l' h) :=
  I_mo ratR ratO w l w0 _ _ (fun b => I_mo ratR ratO w l w0 _ _ (fun b' => by
    have c := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (v0 b) (v0 b')) (to_sub ratR ratO _ _ (cell w' l' w0' h u b b'))
    refine of_cert ratR ratO _ _ _ c ?_
    have e1 := hv b
    have e2 := hv b'
    revert e1 e2
    generalize s w' l' u b = p
    generalize s w' l' u b' = p'
    generalize d w' l' h b b' = z
    generalize G w' l' h u b b' = g
    generalize v b = q
    generalize v b' = q'
    intro e1 e2
    have f : ratR.mul (ratR.mul q q') (ratR.add (ratR.mul (ratR.mul p p') z) (ratR.neg (ratR.mul g g))) =
        ratR.add (ratR.mul (ratR.mul (ratR.mul q p) (ratR.mul q' p')) z) (ratR.neg (ratR.mul (ratR.mul q q') (ratR.mul g g))) := by lib_ring
    rw [f, e1, e2]
    lib_ring))

include w0 w0' v0 hv in
/-- **the loss from trial functions** -/
theorem loss (t C C' : Q) (t0 : ratO.le ratR.zero t) (C0' : ratO.le ratR.zero C') (ht : ratO.le t (ratR.mul C (tG w l w' l' h u v)))
    (hG : ratO.le (ratR.mul (tG w l w' l' h u v) (tG w l w' l' h u v)) (ratR.mul C' (dG w l w' l' h u v))) :
    ratO.le (ratR.mul t t) (ratR.mul (ratR.mul (ratR.mul C C) C') (D w l w' l' h)) := by
  have a := TwGroup.mul2 ratR ratO _ _ _ _ t0 t0 ht ht
  have cc := SphPos.sq0 C
  refine ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ cc (to_sub ratR ratO _ _ hG))
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cc C0') (to_sub ratR ratO _ _ (low w l w' l' w0 w0' h u v v0 hv)))) ?_)
  generalize tG w l w' l' h u v = p
  generalize dG w l w' l' h u v = r
  generalize D w l w' l' h = z
  lib_ring
end

/-- **one trial function for one block** -/
theorem one {Y : Type} (w' : Y → Q) (l' : List Y) (w0' : ∀ y, ratO.le ratR.zero (w' y)) (h : Y → Y → Q) (u : Y → Q) (t C S : Q) (t0 : ratO.le ratR.zero t)
    (hS : I ratR w' l' (fun y => ratR.mul (u y) (u y)) = S) (S0 : YMChain.Pos ratR ratO S)
    (ht : ratO.le (ratR.mul t S) (ratR.mul C (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u y) (u y')) (h y y')))))) :
    ratO.le (ratR.mul t t) (ratR.mul (ratR.mul C C) (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (h y y') (h y y'))))) := by
  have c : ratO.le (ratR.mul (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u y) (u y')) (h y y')))) (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u y) (u y')) (h y y')))))
      (ratR.mul (ratR.mul (I ratR w' l' (fun y => ratR.mul (u y) (u y))) (I ratR w' l' (fun y => ratR.mul (u y) (u y)))) (I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (h y y') (h y y'))))) :=
    cell w' l' w0' (fun (_ : Unit) y (_ : Unit) y' => h y y') (fun _ => u) () ()
  rw [hS] at c
  have tS := ratO.mul_nonneg _ _ t0 S0.1
  have a := TwGroup.mul2 ratR ratO _ _ _ _ tS tS ht ht
  have i0 := (SphPos.inv_pos _ S0).1
  have ei : ratR.mul S (invQ S) = ratR.one := mul_invQ _ S0.2
  revert c a ei i0
  generalize I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (ratR.mul (u y) (u y')) (h y y'))) = g
  generalize I ratR w' l' (fun y => I ratR w' l' (fun y' => ratR.mul (h y y') (h y y'))) = z
  generalize invQ S = i
  intro c a i0 ei
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i0 i0) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ (SphPos.sq0 C) (to_sub ratR ratO _ _ c)))) ?_
  have f : ratR.mul (ratR.mul i i) (ratR.add (ratR.add (ratR.mul (ratR.mul C g) (ratR.mul C g)) (ratR.neg (ratR.mul (ratR.mul t S) (ratR.mul t S)))) (ratR.mul (ratR.mul C C) (ratR.add (ratR.mul (ratR.mul S S) z) (ratR.neg (ratR.mul g g))))) =
      ratR.mul (ratR.mul (ratR.mul S i) (ratR.mul S i)) (ratR.add (ratR.mul (ratR.mul C C) z) (ratR.neg (ratR.mul t t))) := by lib_ring
  rw [f, ei]
  lib_ring

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (gd : Cf ratR j → Bool)

/-- the power of the kernel on the block at x -/
def Kx (x : Cf ratR j) (y y' : Cf ratR n) : Q := V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) (x, y')

/-- **a trial function at every good value (open)** -/
def TrHol (C : Q) : Prop := ∀ x, gd x = true → ∃ (u : Cf ratR n → Q) (S : Q), I ratR (wn w1 n) (ln l1 n) (fun y => ratR.mul (u y) (u y)) = S ∧ YMChain.Pos ratR ratO S ∧
  ratO.le (ratR.mul (tb v n j m s t a b L P N d w1 l1 k x) S)
    (ratR.mul C (I ratR (wn w1 n) (ln l1 n) (fun y => I ratR (wn w1 n) (ln l1 n) (fun y' => ratR.mul (ratR.mul (u y) (u y')) (Kx v n j m s t a b L P N d w1 l1 k x y y')))))

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (w0 : ∀ u, ratO.le ratR.zero (w1 u))

include a0 b0 w0 in
/-- **the loss at the good values from trial functions** -/
theorem good (C : Q) (H : TrHol v n j m s t a b L P N d w1 l1 k gd C) : GoodHol v n j m s t a b L P N d w1 l1 k gd (ratR.mul C C) := fun x hx => by
  obtain ⟨u, S, hS, S0, ht⟩ := H x hx
  exact one (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (Kx v n j m s t a b L P N d w1 l1 k x) u _ C S (HolSup.tb_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k x) hS S0 ht
end

end LowTrial
#print axioms LowTrial.cell
#print axioms LowTrial.low
#print axioms LowTrial.loss
#print axioms LowTrial.one
#print axioms LowTrial.good
