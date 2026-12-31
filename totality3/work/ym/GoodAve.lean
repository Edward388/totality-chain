/-
  ym/GoodAve — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16u): the loss at a good value of the holonomies from one mean value.
  The slice makes 2 k + 2 steps, k = a + q + 1; A_x(y,z) is the kernel of the first a + 1 steps from the point y over the holonomies x (tree links 1) to any
  configuration z of the slice, M the kernel of the steps between.
    fib       for a symmetric kernel V ≥ 0 and points J(y): if u W ≤ A ≤ G u W and the mean of G(y,z) + G(y,z') over the closed paths which start in the
              points J(y) is at most B, B ≥ 1, then t² ≤ 64 B⁴ Σ Σ V^T(J y, J y')²
    MeanG B   **the statement (OPEN)**: at every good x there are such u, W, G with this B
    good      **MeanG B gives HolMean.GoodHol with the constant 64 B⁴**
  The holonomies move freely between the first and the last steps, so nothing is asked about a power of the block at a fixed x, which is not the block of the
  power.  With B uniform in the box, ym/NearPick then bounds the loss of the slice by 1024 B⁴ (48 (M+8)³)^j under its conditions on the numbers.  That B is
  uniform in the box is not proved here; Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxCel
import ym.FibAve
import ym.HolSup

namespace GoodAve

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove BlockFib
open SU2Char (cN)
open FlatLoss (join V')
open HolLoss (Wp V0)
open HolMean (GoodHol)
open FibOne (mk3)
open BoxCel (Md)
open BlockPick (tw tw1 nn1 c4)

/-- the constant: from half of the trace to the trace -/
theorem fin (B z t D : Q) (hz : ratR.mul tw z = ratR.one)
    (h : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg z)) t) (ratR.mul (ratR.add ratR.one (ratR.neg z)) t))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul tw B) (ratR.mul tw B)) (ratR.mul (ratR.mul tw B) (ratR.mul tw B))) D)) :
    ratO.le (ratR.mul t t) (ratR.mul (ratR.mul (cN ratR 64) (ratR.mul (ratR.mul B B) (ratR.mul B B))) D) := by
  have t0 := nn1 _ tw1
  have e : ratR.mul tw (ratR.add ratR.one (ratR.neg z)) = ratR.one := by
    have f : ratR.mul tw (ratR.add ratR.one (ratR.neg z)) = ratR.add tw (ratR.neg (ratR.mul tw z)) := by lib_ring
    rw [f, hz]
    unfold tw
    lib_ring
  have p := ExpProdTail.mul_le_l ratR ratO _ (ratO.mul_nonneg _ _ t0 t0) h
  have e1 : ratR.mul (ratR.mul tw tw) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg z)) t) (ratR.mul (ratR.add ratR.one (ratR.neg z)) t)) = ratR.mul t t := by
    generalize ratR.add ratR.one (ratR.neg z) = r at *
    have f : ratR.mul (ratR.mul tw tw) (ratR.mul (ratR.mul r t) (ratR.mul r t)) = ratR.mul (ratR.mul (ratR.mul tw r) (ratR.mul tw r)) (ratR.mul t t) := by
      generalize tw = o
      lib_ring
    rw [f, e]
    lib_ring
  rw [e1] at p
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  rw [show (64 : Nat) = 4 * 4 * 4 from rfl, SU2CharExp.cN_mul ratR (4 * 4) 4, SU2CharExp.cN_mul ratR 4 4, c4]
  generalize tw = o
  lib_ring

section
variable {A Y : Type} (w : A → Q) (l : List A) (V : A → A → Q) (w0 : ∀ z, ratO.le ratR.zero (w z)) (V00 : ∀ x y, ratO.le ratR.zero (V x y)) (sV : ∀ x y, V x y = V y x)
  (J : Y → A) (w' : Y → Q) (ly : List Y) (w0' : ∀ y, ratO.le ratR.zero (w' y)) (a m : Nat)

include w0 V00 sV w0' in
/-- **the loss over a set of points from the mean of the ratio** -/
theorem fib (u : Y → Q) (W : A → Q) (G : Y → A → Q) (B : Q) (B1 : ratO.le ratR.one B) (u0 : ∀ y, ratO.le ratR.zero (u y)) (W0 : ∀ z, ratO.le ratR.zero (W z))
    (G0 : ∀ y z, ratO.le ratR.zero (G y z)) (lw : ∀ y z, ratO.le (ratR.mul (u y) (W z)) (pow ratR w V l a (J y) z))
    (uw : ∀ y z, ratO.le (pow ratR w V l a (J y) z) (ratR.mul (G y z) (ratR.mul (u y) (W z))))
    (hB : ratO.le (sm ratR (fun y => ratR.mul (w' y) (FibAve.gm ratR l (Md ratR w l V m) (fun y z => pow ratR w V l a (J y) z) G y)) ly)
      (ratR.mul B (sm ratR (fun y => ratR.mul (w' y) (mk3 ratR l (Md ratR w l V m) (fun z => pow ratR w V l a (J y) z) (fun z => pow ratR w V l a (J y) z))) ly))) :
    ratO.le (ratR.mul (I ratR w' ly (fun y => pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y))) (I ratR w' ly (fun y => pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y))))
      (ratR.mul (ratR.mul (cN ratR 64) (ratR.mul (ratR.mul B B) (ratR.mul B B)))
        (I ratR w' ly (fun y => I ratR w' ly (fun y' => ratR.mul (pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y')) (pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y')))))) := by
  have t0 := nn1 _ tw1
  have B0 := nn1 _ B1
  have c1 : ratO.le ratR.one (ratR.mul tw B) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ B1) B0) ?_
    unfold tw
    lib_ring
  have c0 := nn1 _ c1
  have pc := HomPos.pos_ge _ c1
  have k0 := (SphPos.inv_pos _ pc).1
  have ek : ratR.mul (invQ (ratR.mul tw B)) (ratR.mul tw B) = ratR.one := (ratR.mul_comm _ _).trans (mul_invQ _ pc.2)
  have ez : ratR.mul tw (ratR.mul (invQ (ratR.mul tw B)) B) = ratR.one := by
    refine Eq.trans ?_ ek
    generalize invQ (ratR.mul tw B) = i
    generalize tw = o
    lib_ring
  have z0 := ratO.mul_nonneg _ _ k0 B0
  have d1 : ratO.le (ratR.mul (invQ (ratR.mul tw B)) B) ratR.one := by
    refine of_cert ratR ratO _ _ _ z0 ?_
    rw [← ez]
    generalize ratR.mul (invQ (ratR.mul tw B)) B = z
    unfold tw
    lib_ring
  have pg : ∀ y z, YMChain.Pos ratR ratO (ratR.add (ratR.mul tw B) (G y z)) := fun y z => HomPos.pos_ge _ (by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) (G0 y z)) ?_
    generalize ratR.mul tw B = r
    generalize G y z = r'
    lib_ring)
  have P0 : ∀ n x y, ratO.le ratR.zero (pow ratR w V l n x y) := fun n x y => pow_nn ratR ratO w V l w0 V00 n x y
  have r := FibAve.loss ratR ratO l (Md ratR w l V m) (fun y z => pow ratR w V l a (J y) z) w' ly
    (fun z z' => ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (w0 z) (P0 m z z')) (w0 z')) (fun y z => P0 a _ _) G (fun y z => invQ (ratR.add (ratR.mul tw B) (G y z))) G0
    (fun y z => (SphPos.inv_pos _ (pg y z)).1) (ratR.mul tw B) (invQ (ratR.mul tw B)) c0 k0 ek (fun y z => (ratR.mul_comm _ _).trans (mul_invQ _ (pg y z).2))
    u W u0 W0 w0' lw uw B hB d1
  have e : ∀ y y', mk3 ratR l (Md ratR w l V m) (fun z => pow ratR w V l a (J y) z) (fun z => pow ratR w V l a (J y') z) = pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y') :=
    fun y y' => (BoxCel.thr ratR w l V sV a m (J y) (J y')).symm
  have e1 : sm ratR (fun y => ratR.mul (w' y) (mk3 ratR l (Md ratR w l V m) (fun z => pow ratR w V l a (J y) z) (fun z => pow ratR w V l a (J y) z))) ly =
      I ratR w' ly (fun y => pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y)) := sm_cg ratR _ _ (fun y => congrArg (ratR.mul (w' y)) (e y y)) ly
  have e2 : sm ratR (fun y => ratR.mul (w' y) (sm ratR (fun y' => ratR.mul (w' y') (ratR.mul (mk3 ratR l (Md ratR w l V m) (fun z => pow ratR w V l a (J y) z) (fun z => pow ratR w V l a (J y') z))
      (mk3 ratR l (Md ratR w l V m) (fun z => pow ratR w V l a (J y) z) (fun z => pow ratR w V l a (J y') z)))) ly)) ly =
      I ratR w' ly (fun y => I ratR w' ly (fun y' => ratR.mul (pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y')) (pow ratR w V l (a + (m + a + 1) + 1) (J y) (J y')))) :=
    sm_cg ratR _ _ (fun y => congrArg (ratR.mul (w' y)) (sm_cg ratR _ _ (fun y' => congrArg (fun s => ratR.mul (w' y') (ratR.mul s s)) (e y y')) ly)) ly
  have r' := r
  rw [e1, e2] at r'
  exact fin B _ _ _ ez r'
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (a1 q : Nat)
variable (gd : Cf ratR j → Bool)

/-- the point of the slice over x -/
def pj (x : Cf ratR j) (y : Cf ratR n) : Cf ratR (n + j + m) := join (n + j) m (cfG ratR m).on (join n j x y)

/-- the kernel of the first and of the last steps -/
def Ax (x : Cf ratR j) (y : Cf ratR n) (z : Cf ratR (n + j + m)) : Q :=
  pow ratR (wn w1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (ln l1 (n + j + m)) a1 (pj n j m x y) z
/-- the kernel of the steps between -/
def Mm : Cf ratR (n + j + m) → Cf ratR (n + j + m) → Q :=
  Md ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (q + q + 1)

/-- **the first and the last steps are close to a product in the mean, at the good values (open)** -/
def MeanG (B : Q) : Prop := ∀ x, gd x = true → ∃ (u : Cf ratR n → Q) (W : Cf ratR (n + j + m) → Q) (G : Cf ratR n → Cf ratR (n + j + m) → Q),
  ((∀ y, ratO.le ratR.zero (u y)) ∧ (∀ z, ratO.le ratR.zero (W z)) ∧ ∀ y z, ratO.le ratR.zero (G y z)) ∧
  (∀ y z, ratO.le (ratR.mul (u y) (W z)) (Ax v n j m s t a b L P N d w1 l1 a1 x y z)) ∧
  (∀ y z, ratO.le (Ax v n j m s t a b L P N d w1 l1 a1 x y z) (ratR.mul (G y z) (ratR.mul (u y) (W z)))) ∧
  ratO.le (sm ratR (fun y => ratR.mul (wn w1 n y) (FibAve.gm ratR (ln l1 (n + j + m)) (Mm v n j m s t a b L P N d w1 l1 q) (Ax v n j m s t a b L P N d w1 l1 a1 x) G y)) (ln l1 n))
    (ratR.mul B (sm ratR (fun y => ratR.mul (wn w1 n y) (mk3 ratR (ln l1 (n + j + m)) (Mm v n j m s t a b L P N d w1 l1 q) (Ax v n j m s t a b L P N d w1 l1 a1 x y)
      (Ax v n j m s t a b L P N d w1 l1 a1 x y))) (ln l1 n)))

variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : 12 * dgr a b L P (N + d) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + d) * 2) ≤ E)

include hL hP a0 b0 w0 w11 hq hE hE' in
/-- **the loss at the good values from the mean** -/
theorem good (B : Q) (B1 : ratO.le ratR.one B) (H : MeanG v n j m s t a b L P N d w1 l1 a1 q gd B) :
    GoodHol v n j m s t a b L P N d w1 l1 (a1 + q + 1) gd (ratR.mul (cN ratR 64) (ratR.mul (ratR.mul B B) (ratR.mul B B))) := fun x hx => by
  obtain ⟨u, W, G, ⟨u0, W0, G0⟩, lw, uw, hB⟩ := H x hx
  have sW : ∀ x y, Wt (n + j + m) v s t a b L P (N + d) w1 l1 x y = Wt (n + j + m) v s t a b L P (N + d) w1 l1 y x :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + d) w1 l1 w0 w11 E hq hE hE' 0).1
  have r := fib (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + d) w1 l1) (wn_nn w1 w0 _) (EndHop.wt_nn _ v s t a b L P a0 b0 N d w1 l1 w0) sW
    (pj n j m x) (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) a1 (q + q + 1) u W G B B1 u0 W0 G0 lw uw hB
  rw [show a1 + (q + q + 1 + a1 + 1) + 1 = a1 + q + 1 + (a1 + q + 1) + 1 by lib_nat] at r
  exact r
end

end GoodAve
#print axioms GoodAve.fin
#print axioms GoodAve.fib
#print axioms GoodAve.good
