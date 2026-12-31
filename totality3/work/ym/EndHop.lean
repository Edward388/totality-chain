/-
  ym/EndHop — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16p): an end of a path is moved in one step only.
  In ym/BlockMove, ym/BlockEnds and ym/BallEnd the displacement is spread over all T steps and each step has a cost, so the constant is κ^T.
  Here only the step next to the end is changed; the others are untouched and cost nothing.  No invariance of a sum is used.
    left, right   V(x,z)² ≤ κ V(x₁,z) V(x₂,z) for all z gives the same inequality, with the same κ, for every power of V; the same on the right
    both          both ends: κ²
    hop_l, hop_r  the slice kernel with the time links summed: **W(x,z)² ≤ κ W(x g,z) W(x g⁻¹,z)**, and on the right
    one, two      **W^T(p,q)² ≤ κ W^T(p, q g) W^T(p, q g⁻¹) and W^T(p,q)² ≤ κ² W^T(p g, q g) W^T(p g⁻¹, q g⁻¹) for every T ≥ 2**
    blocks, diag  D(x)² ≤ κ² h(x, x g) h(x, x g⁻¹) and D(x)² ≤ κ⁴ D(x g) D(x g⁻¹)
    ball          **μ_n p(y,y)² ≤ κ Σ_y' w(y') p(y,y')²**, ym/BallEnd with κ in the place of κ^(T+1)
  The price: the time links of that one step see the whole displacement, so 2 τ ≥ θ² here in the place of 2 τ ≥ (θ/T)².  For the few closing
  links this is of the same order as the cost of the plaquettes of one step.  What is not removed: κ counts the links and plaquettes which are
  touched, and the bound K₀^(2T) of ym/BlockEnds still contains T.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BlockEnds
import ym.BallEnd

namespace EndHop

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss BlockMove
open SlicePath (smb s1b smb_t pth pth0 pth1)
open MoveLocal (Off ct rp)
open SU2Char (cN)
open FlatLoss (join V')
open HolLoss (Wp V0 pn_joiny)
open SliceCut (pt3)
open TrFloor (un mun)

/-! ## the powers of a kernel -/

section
variable {A : Type} (w : A → Q) (l : List A) (V : A → A → Q) (w0 : ∀ z, ratO.le ratR.zero (w z)) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (κ : Q) (κ0 : ratO.le ratR.zero κ)

/-- Cauchy and Schwarz for a weighted sum -/
theorem wc {B : Type} (u : B → Q) (m : List B) (u0 : ∀ z, ratO.le ratR.zero (u z)) (k : Q) (k0 : ratO.le ratR.zero k) (f f1 f2 : B → Q) (h0 : ∀ z, ratO.le ratR.zero (f z))
    (h1 : ∀ z, ratO.le ratR.zero (f1 z)) (h2 : ∀ z, ratO.le ratR.zero (f2 z)) (h : ∀ z, ratO.le (ratR.mul (f z) (f z)) (ratR.mul k (ratR.mul (f1 z) (f2 z)))) :
    ratO.le (ratR.mul (I ratR u m f) (I ratR u m f)) (ratR.mul k (ratR.mul (I ratR u m f1) (I ratR u m f2))) :=
  HolMove.cs_r ratR ratO rtQ IntBox.one_nn' k k0 (fun z => ratR.mul (u z) (f z)) (fun z => ratR.mul (u z) (f1 z)) (fun z => ratR.mul (u z) (f2 z))
    (fun z => ratO.mul_nonneg _ _ (u0 z) (h0 z)) (fun z => ratO.mul_nonneg _ _ (u0 z) (h1 z)) (fun z => ratO.mul_nonneg _ _ (u0 z) (h2 z)) (fun z => by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (u z)) (to_sub ratR ratO _ _ (h z))) ?_
      generalize f z = a
      generalize f1 z = b
      generalize f2 z = c
      generalize u z = v
      lib_ring) m

include w0 V0 κ0 in
/-- **the left end of a power** -/
theorem left (x x1 x2 : A) (h : ∀ z, ratO.le (ratR.mul (V x z) (V x z)) (ratR.mul κ (ratR.mul (V x1 z) (V x2 z)))) : ∀ n y,
    ratO.le (ratR.mul (pow ratR w V l n x y) (pow ratR w V l n x y)) (ratR.mul κ (ratR.mul (pow ratR w V l n x1 y) (pow ratR w V l n x2 y)))
  | 0, y => h y
  | n + 1, y => by
    have P := pow_nn ratR ratO w V l w0 V0 n
    refine wc w l w0 κ κ0 (fun z => ratR.mul (V x z) (pow ratR w V l n z y)) (fun z => ratR.mul (V x1 z) (pow ratR w V l n z y)) (fun z => ratR.mul (V x2 z) (pow ratR w V l n z y))
      (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ?_)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (pow ratR w V l n z y)) (to_sub ratR ratO _ _ (h z))) ?_
    generalize pow ratR w V l n z y = p
    generalize V x z = a
    generalize V x1 z = b
    generalize V x2 z = c
    lib_ring

include w0 V0 κ0 in
/-- **the right end of a power** -/
theorem right (y y1 y2 : A) (h : ∀ z, ratO.le (ratR.mul (V z y) (V z y)) (ratR.mul κ (ratR.mul (V z y1) (V z y2)))) : ∀ n x,
    ratO.le (ratR.mul (pow ratR w V l n x y) (pow ratR w V l n x y)) (ratR.mul κ (ratR.mul (pow ratR w V l n x y1) (pow ratR w V l n x y2)))
  | 0, x => h x
  | n + 1, x => by
    have P := pow_nn ratR ratO w V l w0 V0 n
    refine wc w l w0 κ κ0 (fun z => ratR.mul (V x z) (pow ratR w V l n z y)) (fun z => ratR.mul (V x z) (pow ratR w V l n z y1)) (fun z => ratR.mul (V x z) (pow ratR w V l n z y2))
      (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ?_)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (V x z)) (to_sub ratR ratO _ _ (right y y1 y2 h n z))) ?_
    generalize pow ratR w V l n z y = p
    generalize pow ratR w V l n z y1 = a
    generalize pow ratR w V l n z y2 = b
    generalize V x z = c
    lib_ring

include w0 V0 κ0 in
/-- **both ends of a power** with at least two steps -/
theorem both (x x1 x2 y y1 y2 : A) (h : ∀ z, ratO.le (ratR.mul (V x z) (V x z)) (ratR.mul κ (ratR.mul (V x1 z) (V x2 z))))
    (h' : ∀ z, ratO.le (ratR.mul (V z y) (V z y)) (ratR.mul κ (ratR.mul (V z y1) (V z y2)))) (n : Nat) :
    ratO.le (ratR.mul (pow ratR w V l (n + 1) x y) (pow ratR w V l (n + 1) x y))
      (ratR.mul (ratR.mul κ κ) (ratR.mul (pow ratR w V l (n + 1) x1 y1) (pow ratR w V l (n + 1) x2 y2))) := by
  have P := pow_nn ratR ratO w V l w0 V0 n
  refine wc w l w0 (ratR.mul κ κ) (ratO.mul_nonneg _ _ κ0 κ0) (fun z => ratR.mul (V x z) (pow ratR w V l n z y)) (fun z => ratR.mul (V x1 z) (pow ratR w V l n z y1)) (fun z => ratR.mul (V x2 z) (pow ratR w V l n z y2))
    (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ratO.mul_nonneg _ _ (V0 _ _) (P _ _)) (fun z => ?_)
  have r := to_sub ratR ratO _ _ (right w l V w0 V0 κ κ0 y y1 y2 h' n z)
  have q := to_sub ratR ratO _ _ (h z)
  have s := SphPos.sq0 (V x z)
  have m := ratO.mul_nonneg _ _ κ0 (ratO.mul_nonneg _ _ (P z y1) (P z y2))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ s r) (ratO.mul_nonneg _ _ m q)) ?_
  generalize pow ratR w V l n z y = p
  generalize pow ratR w V l n z y1 = a
  generalize pow ratR w V l n z y2 = b
  generalize V x z = c
  generalize V x1 z = c1
  generalize V x2 z = c2
  lib_ring
end

/-! ## the kernel of a slice -/

theorem off_on (n : Nat) (r : Nat → Bool) : Off n r (cfG ratR n).on := fun l _ => vl_on n l

/-- a small displacement and no displacement -/
theorem two_on (n : Nat) (θ τ : Q) (g : Cf ratR n) (hs : smb θ n g = true) (hτ : ratO.le (ratR.mul θ θ) (ratR.add τ τ)) (τ0 : ratO.le ratR.zero τ) :
    Two n θ τ g (cfG ratR n).on := by
  have S := smb_t θ n g hs
  have q := SlicePath.two n g θ τ ratR.one ratR.zero S IntBox.one_nn' (ratO.le_refl _) (ratO.le_refl _) IntBox.one_nn' (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) hτ) τ0
  rw [pth1 θ n g S, pth0] at q
  exact q

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u))
variable (r : Nat → Bool) (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul θ θ) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct r L) (ct (rp r) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

include a0 b0 w0 in
theorem wt_nn (x y : Cf ratR n) : ratO.le ratR.zero (Wt n v s t a b L P (N + d) w1 l1 x y) :=
  I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun _ => ve_nn _ a b L P a0 b0 (N + d) _ _)

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **one step, the left end is moved** -/
theorem hop_l (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (x z : Cf ratR n) :
    ratO.le (ratR.mul (Wt n v s t a b L P (N + d) w1 l1 x z) (Wt n v s t a b L P (N + d) w1 l1 x z))
      (ratR.mul κ (ratR.mul (Wt n v s t a b L P (N + d) w1 l1 ((cfG ratR n).mu x g) z) (Wt n v s t a b L P (N + d) w1 l1 ((cfG ratR n).mu x ((cfG ratR n).iv g)) z))) := by
  have V00 := ve_nn n a b L P a0 b0 (N + d)
  refine wc (wn w1 v) (ln l1 v) (wn_nn w1 w0 v) κ κ0 (fun h => Ve n a b L P (N + d) x (ga v n s t h z)) (fun h => Ve n a b L P (N + d) ((cfG ratR n).mu x g) (ga v n s t h z))
    (fun h => Ve n a b L P (N + d) ((cfG ratR n).mu x ((cfG ratR n).iv g)) (ga v n s t h z)) (fun _ => V00 _ _) (fun _ => V00 _ _) (fun _ => V00 _ _) (fun h => ?_)
  have q := MoveLocal.step n r a b L P a0 b0 N d hN θ τ c κ θ0 c0 hc hκ g (cfG ratR n).on (two_on n θ τ g hs hτ τ0) o (off_on n r) x (ga v n s t h z)
  rw [(cfG ratR n).iv1, (cfG ratR n).mu1] at q
  exact q

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **one step, the right end is moved** -/
theorem hop_r (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (z y : Cf ratR n) :
    ratO.le (ratR.mul (Wt n v s t a b L P (N + d) w1 l1 z y) (Wt n v s t a b L P (N + d) w1 l1 z y))
      (ratR.mul κ (ratR.mul (Wt n v s t a b L P (N + d) w1 l1 z ((cfG ratR n).mu y g)) (Wt n v s t a b L P (N + d) w1 l1 z ((cfG ratR n).mu y ((cfG ratR n).iv g))))) := by
  have V00 := ve_nn n a b L P a0 b0 (N + d)
  refine wc (wn w1 v) (ln l1 v) (wn_nn w1 w0 v) κ κ0 (fun h => Ve n a b L P (N + d) z (ga v n s t h y)) (fun h => Ve n a b L P (N + d) z (ga v n s t h ((cfG ratR n).mu y g)))
    (fun h => Ve n a b L P (N + d) z (ga v n s t h ((cfG ratR n).mu y ((cfG ratR n).iv g)))) (fun _ => V00 _ _) (fun _ => V00 _ _) (fun _ => V00 _ _) (fun h => ?_)
  have hs' : smb θ n (SliceTK.cj n v t h g) = true := (SliceEnd.sm_cj θ n v t h g).trans hs
  have q := MoveLocal.step n r a b L P a0 b0 N d hN θ τ c κ θ0 c0 hc hκ (cfG ratR n).on (SliceTK.cj n v t h g) (BlockEnds.two_sy n θ τ _ _ (two_on n θ τ _ hs' hτ τ0)) (off_on n r) (off_cj n v t r h g o) z (ga v n s t h y)
  rw [SliceTK.ci, SliceTK.tc, SliceTK.tc, (cfG ratR n).iv1, (cfG ratR n).mu1] at q
  exact q

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **one end of the power of the slice kernel, without the number of steps** -/
theorem one (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (i : Nat) (x y : Cf ratR n) :
    ratO.le (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) i x y) (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) i x y))
      (ratR.mul κ (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) i x ((cfG ratR n).mu y g))
        (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) i x ((cfG ratR n).mu y ((cfG ratR n).iv g))))) :=
  right (wn w1 n) (ln l1 n) _ (wn_nn w1 w0 n) (wt_nn n v s t a b L P a0 b0 N d w1 l1 w0) κ κ0 y _ _
    (fun z => hop_r n v s t a b L P a0 b0 N d hN w1 l1 w0 r θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 g o hs z y) i x

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **both ends of the power of the slice kernel, without the number of steps** -/
theorem two (g : Cf ratR n) (o : Off n r g) (hs : smb θ n g = true) (i : Nat) (x y : Cf ratR n) :
    ratO.le (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (i + 1) x y) (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (i + 1) x y))
      (ratR.mul (ratR.mul κ κ) (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (i + 1) ((cfG ratR n).mu x g) ((cfG ratR n).mu y g))
        (pow ratR (wn w1 n) (Wt n v s t a b L P (N + d) w1 l1) (ln l1 n) (i + 1) ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv g))))) :=
  both (wn w1 n) (ln l1 n) _ (wn_nn w1 w0 n) (wt_nn n v s t a b L P a0 b0 N d w1 l1 w0) κ κ0 x _ _ y _ _
    (fun z => hop_l n v s t a b L P a0 b0 N d hN w1 l1 w0 r θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 g o hs x z)
    (fun z => hop_r n v s t a b L P a0 b0 N d hN w1 l1 w0 r θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 g o hs z y) i
end

/-! ## the blocks -/

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (k : Nat)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul θ θ) (ratR.add τ τ))
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ)) (κ0 : ratO.le ratR.zero κ)

include a0 b0 w0 in
theorem wp_nn (p q : Cf ratR (n + j + m)) : ratO.le ratR.zero (Wp v n j m s t a b L P (N + d) w1 l1 k p q) :=
  pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _) (wt_nn _ v s t a b L P a0 b0 N d w1 l1 w0) (k + k + 1) p q

section
variable (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (rk m j) L) (ct (rp (rk m j)) P)) c)

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **the first inequality of ym/FibMove for the slice, without the number of steps** -/
theorem blocks (g : Cf ratR j) (hs : smb θ (n + j + m) (gj n j m g) = true) (x : Cf ratR j) :
    ratO.le (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x x) (hb v n j m s t a b L P N d w1 l1 k x x))
      (ratR.mul (ratR.mul κ κ)
        (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x ((cfG ratR j).mu x g)) (hb v n j m s t a b L P N d w1 l1 k x ((cfG ratR j).mu x ((cfG ratR j).iv g))))) := by
  have W0 := wp_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k
  refine hs_two (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) κ κ0
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) (x, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) ((cfG ratR j).mu x g, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) ((cfG ratR j).mu x ((cfG ratR j).iv g), y'))
    (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun y y' => ?_)
  have e := one (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 (rk m j) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 (gj n j m g) (off_gj n j g m) hs (k + k + 1)
    (join (n + j) m (cfG ratR m).on (join n j x y)) (join (n + j) m (cfG ratR m).on (join n j x y'))
  rw [gj_iv, gj_mu, gj_mu] at e
  exact e

include a0 b0 hN w0 θ0 τ0 c0 hτ hc hκ κ0 in
/-- **the diagonal blocks, without the number of steps** -/
theorem diag (g : Cf ratR j) (hs : smb θ (n + j + m) (gj n j m g) = true) (x : Cf ratR j) :
    ratO.le (ratR.mul (hb v n j m s t a b L P N d w1 l1 k x x) (hb v n j m s t a b L P N d w1 l1 k x x))
      (ratR.mul (ratR.mul (ratR.mul κ κ) (ratR.mul κ κ))
        (ratR.mul (hb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu x g) ((cfG ratR j).mu x g))
          (hb v n j m s t a b L P N d w1 l1 k ((cfG ratR j).mu x ((cfG ratR j).iv g)) ((cfG ratR j).mu x ((cfG ratR j).iv g))))) := by
  have W0 := wp_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k
  refine hs_two (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (ratR.mul κ κ) (ratO.mul_nonneg _ _ κ0 κ0)
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) (x, y) (x, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) ((cfG ratR j).mu x g, y) ((cfG ratR j).mu x g, y'))
    (fun y y' => V' n j (V0 (n + j) m (Wp v n j m s t a b L P (N + d) w1 l1 k)) ((cfG ratR j).mu x ((cfG ratR j).iv g), y) ((cfG ratR j).mu x ((cfG ratR j).iv g), y'))
    (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun _ _ => W0 _ _) (fun y y' => ?_)
  have e := two (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 (rk m j) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0 (gj n j m g) (off_gj n j g m) hs (k + k)
    (join (n + j) m (cfG ratR m).on (join n j x y)) (join (n + j) m (cfG ratR m).on (join n j x y'))
  rw [gj_iv, gj_mu, gj_mu, gj_mu, gj_mu] at e
  exact e
end

variable (hc : ratO.le (FlatStep.cs ratR a b τ θ (ct (fun _ => true) L) (ct (rp (fun _ => true)) P)) c) (o1 : s1b θ (qo ratR) = true) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hE : 12 * dgr a b L P (N + d) ≤ E)

include a0 b0 hN w0 w11 hq hE θ0 o1 τ0 c0 hτ hc hκ κ0 in
/-- **the value at a point of the block and the squares over the block, without the number of steps** -/
theorem ball (x : Cf ratR j) (y : Cf ratR n) :
    ratO.le (ratR.mul (mun θ w1 l1 n) (ratR.mul ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y)) ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y))))
      (ratR.mul κ (I ratR (wn w1 n) (ln l1 n) (fun y' => ratR.mul ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y')) ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y'))))) := by
  have W0 := wp_nn v n j m s t a b L P a0 b0 N d w1 l1 w0 k
  have tV : TK (dgr a b L P (N + d)) (n + j + m) (Wp v n j m s t a b L P (N + d) w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P (N + d)) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) (N + d))) (wn w1 v) (ln l1 v)) (k + k + 1)
  have pf : PN (dgr a b L P (N + d)) n (fun y' => (Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y')) :=
    pn_joiny _ n j x _ (pn_joiny _ (n + j) m (cfG ratR m).on _ (tk_y _ _ _ (pt3 n j m x y) tV))
  refine BallEnd.ball_avg n w1 l1 w0 w11 E hq (fun y' => (Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y')) (un θ n) _ pf
    (Nat.le_trans (by lib_nat_le) hE) _ κ0 y (fun g => ?_)
  show ratO.le (ratR.mul (cond (smb θ n g) ratR.one ratR.zero) _) _
  cases e : smb θ n g with
  | false =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ κ0 (ratO.mul_nonneg _ _ (W0 _ _) (W0 _ _)))
    show ratR.mul ratR.zero _ = ratR.zero
    generalize ratR.mul ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y)) ((Wp v n j m s t a b L P (N + d) w1 l1 k) (pt3 n j m x y) (pt3 n j m x y)) = z
    lib_ring
  | true =>
    have hs : smb θ (n + j + m) (pt3 n j m (cfG ratR j).on g) = true :=
      (BlockFib.smb_l θ o1 (n + j) _ m).trans ((BlockFib.smb_l θ o1 n g j).trans e)
    have q := one (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 (fun _ => true) θ τ c κ θ0 τ0 c0 hτ hc hκ κ0
      (pt3 n j m (cfG ratR j).on g) (fun _ h => Bool.noConfusion h) hs (k + k + 1) (pt3 n j m x y) (pt3 n j m x y)
    rw [BallEnd.pt3_iv, BallEnd.pt3_mu, BallEnd.pt3_mu] at q
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
    exact ratR.one_mul _
end

end EndHop
#print axioms EndHop.wc
#print axioms EndHop.left
#print axioms EndHop.right
#print axioms EndHop.both
#print axioms EndHop.off_on
#print axioms EndHop.two_on
#print axioms EndHop.wt_nn
#print axioms EndHop.hop_l
#print axioms EndHop.hop_r
#print axioms EndHop.one
#print axioms EndHop.two
#print axioms EndHop.wp_nn
#print axioms EndHop.blocks
#print axioms EndHop.diag
#print axioms EndHop.ball
