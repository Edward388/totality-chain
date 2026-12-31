/-
  ym/SliceCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47h): the large fields of a slice are dropped.
  First for a kernel V as in ym/LargeCut, with a second weight 0 ≤ h ≤ 1 on the end points of the paths.
    loss2     **if t₁² ≤ c D₁ for the small fields, end points included, and (n + 1) η K₀^(n+1) ≤ δ t₁ then t² ≤ (1 + δ)² c D**
  Then for the kernel of a slice: a configuration z is large when b (|P| − Σ_p re z_p) ≥ d + 1, P the plaquettes of the slice.
    ve_cut    the kernel at a pair with a large member is at most 2^(−d) K₀, K₀ = E(2 M) its largest value
    wt_cut    the same after the average over the time links
    at_x      the loss at one value x from the same inequality for the small fields at x, if (1 + δ) (n + 1) η K₀^(n+1) ≤ δ t(x)
    one       **BlockFib.OneHol with (1 + δ)² c from the same inequality for the small fields (open)**, η = 2^(−d)
  In the condition (n + 1) η K₀^(n+1) ≤ δ t₁ the ratio of t₁ to K₀^(n+1) is expected to be a power of 1/b to the number of links times T, so
  d must exceed that number times log b, and a large field has an energy of that order divided by b: this is a small number only for boxes
  small compared with a power of b (an estimate, not proved here).
  Lean 4 core only, no axioms.
-/
import ym.LargeCut
import ym.BlockFib

namespace SliceCut

section
open YMChain UVRec GaussSum CellLoss PathShift CubeMono LargeCut
open SU2Char (cN)
open HolMove (kk kk_nn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P B : Type} (w : P → R) (l : List P) (V : P → P → R) (g : P → R)
variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g0 : ∀ z, O.le K.zero (g z)) (g1 : ∀ z, O.le (g z) K.one)
variable (W1 : sm K w l = K.one) (K0 η : R) (nK : O.le K.zero K0) (VK : ∀ x y, O.le (V x y) K0) (nη : O.le K.zero η)
  (hl : ∀ x z, O.le (K.mul (K.add K.one (K.neg (g z))) (V x z)) (K.mul η K0))
variable (w' : B → R) (l' : List B) (w0' : ∀ y, O.le K.zero (w' y)) (W1' : sm K w' l' = K.one) (e : B → P)
  (h : B → R) (h0 : ∀ y, O.le K.zero (h y)) (h1 : ∀ y, O.le (h y) K.one) (hh : ∀ y z, O.le (K.mul (K.add K.one (K.neg (h y))) (V (e y) z)) (K.mul η K0))

include w0 V0 W1 nK VK h1 hh in
/-- a large end point -/
theorem end_le (y : B) : ∀ n z, O.le (K.mul (K.add K.one (K.neg (h y))) (pow K w V l n (e y) z)) (K.mul η (kk K K0 n))
  | 0, z => hh y z
  | n + 1, z => by
    have k0 := kk_nn K O K0 nK n
    show O.le (K.mul _ (I K w l (fun u => K.mul (V (e y) u) (pow K w V l n u z)))) _
    rw [← I_c]
    refine O.le_trans _ _ _ (I_mo K O w l w0 _ (fun _ => K.mul (K.mul η K0) (kk K K0 n)) (fun u => ?_)) (TripleE.le_of_eq' K O _ _ ((av_c K w l W1 _).trans (K.mul_assoc _ _ _)))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (K.mul_assoc _ _ _).symm) ?_
    exact PlaqMove.mul_sq K O _ _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (h1 y)) (V0 _ _)) k0 (hh y u) (LargeCut.pow_le K O w l V w0 V0 W1 K0 nK VK n u z)

include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' h1 hh in
/-- the trace is at most that of the small fields and the cut -/
theorem tr_le (n : Nat) : O.le (tr K l V w' l' e w n) (K.add (tr K l V (ws K w' h) l' e (ws K w g) n) (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n)))) := by
  have r0 := rem_nn K O w l V g w0 V0 g0 g1 n
  have es : tr K l V (ws K w' h) l' e (ws K w g) n = I K w' l' (fun y => K.mul (h y) (pow K (ws K w g) V l n (e y) (e y))) := ws_I K w' l' h _
  have i := I_mo K O w' l' w0' (fun y => pow K w V l n (e y) (e y)) (fun y => K.add (K.mul (h y) (pow K (ws K w g) V l n (e y) (e y))) (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n)))) (fun y => by
    have a1 := rem_le K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl n (e y) (e y)
    have a2 := end_le K O w l V w0 V0 W1 K0 η nK VK e h h1 hh y n (e y)
    have a3 := O.mul_nonneg _ _ (to_sub K O _ _ (h1 y)) (r0 (e y) (e y))
    have s := split K w l V g n (e y) (e y)
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ a1) (to_sub K O _ _ a2)) a3) ?_
    show K.add (K.add _ (K.mul (K.add K.one (cN K n)) _)) _ = _
    rw [s]
    generalize pow K (ws K w g) V l n (e y) (e y) = p
    generalize rem K w l V g n (e y) (e y) = q
    generalize h y = r
    generalize cN K n = z
    generalize kk K K0 n = k
    lib_ring)
  rw [I_ad, av_c K w' l' W1', ← es] at i
  exact i


include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' h0 h1 hh in
/-- **the loss from the loss of the small fields, end points included** -/
theorem loss2 (n : Nat) (c δ : R) (nc : O.le K.zero c) (nδ : O.le K.zero (K.add K.one δ))
    (hs : O.le (K.mul (tr K l V (ws K w' h) l' e (ws K w g) n) (tr K l V (ws K w' h) l' e (ws K w g) n)) (K.mul c (sq K l V (ws K w' h) l' e (ws K w g) n)))
    (hδ : O.le (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n))) (K.mul δ (tr K l V (ws K w' h) l' e (ws K w g) n))) :
    O.le (K.mul (tr K l V w' l' e w n) (tr K l V w' l' e w n)) (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul c (sq K l V w' l' e w n))) := by
  have u0 : ∀ z, O.le K.zero (ws K w g z) := fun z => O.mul_nonneg _ _ (g0 z) (w0 z)
  have p0 := pow_nn K O w V l w0 V0 n
  have q0 := pow_nn K O (ws K w g) V l u0 V0 n
  have r0 := rem_nn K O w l V g w0 V0 g0 g1 n
  have le : ∀ x y, O.le (pow K (ws K w g) V l n x y) (pow K w V l n x y) := fun x y => of_cert K O _ _ _ (r0 x y) (by
    rw [split K w l V g n x y]
    generalize pow K (ws K w g) V l n x y = p
    generalize rem K w l V g n x y = q
    lib_ring)
  have a := tr_le K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h1 hh n
  have t0 : O.le K.zero (tr K l V w' l' e w n) := I_nn K O w' l' w0' _ (fun y => p0 _ _)
  have b : O.le (tr K l V w' l' e w n) (K.mul (K.add K.one δ) (tr K l V (ws K w' h) l' e (ws K w g) n)) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ hδ)) ?_
    lib_ring
  have dr : ∀ f f' : B → R, (∀ y, O.le K.zero (f y)) → (∀ y, O.le (f y) (f' y)) → O.le (I K (ws K w' h) l' f) (I K w' l' f') := fun f f' f0 ff => by
    rw [ws_I]
    refine I_mo K O w' l' w0' _ _ (fun y => ?_)
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (ff y)) (O.mul_nonneg _ _ (to_sub K O _ _ (h1 y)) (f0 y))) ?_
    generalize f y = p
    generalize f' y = q
    generalize h y = r
    lib_ring
  have wh0 : ∀ y, O.le K.zero (ws K w' h y) := fun y => O.mul_nonneg _ _ (h0 y) (w0' y)
  have d : O.le (sq K l V (ws K w' h) l' e (ws K w g) n) (sq K l V w' l' e w n) :=
    dr _ _ (fun y => I_nn K O _ l' wh0 _ (fun y' => TwistGap.sq0 K O _)) (fun y => dr _ _ (fun y' => TwistGap.sq0 K O _) (fun y' => PlaqMove.mul_sq K O _ _ _ _ (q0 _ _) (p0 _ _) (le _ _) (le _ _)))
  have s := PlaqMove.mul_sq K O _ _ _ _ t0 (O.le_trans _ _ _ t0 b) b b
  have dd := O.mul_nonneg _ _ nδ nδ
  have s1 := O.mul_nonneg _ _ dd (to_sub K O _ _ hs)
  have s2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ dd nc) (to_sub K O _ _ d)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ s) (nn_add K O _ _ s1 s2)) ?_
  lib_ring

include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' h0 h1 hh in
/-- **the same with the condition on the numbers for the whole trace** -/
theorem loss3 (n : Nat) (c δ : R) (nc : O.le K.zero c) (nδ : O.le K.zero δ) (nδ1 : O.le K.zero (K.add K.one δ))
    (hs : O.le (K.mul (tr K l V (ws K w' h) l' e (ws K w g) n) (tr K l V (ws K w' h) l' e (ws K w g) n)) (K.mul c (sq K l V (ws K w' h) l' e (ws K w g) n)))
    (hδ : O.le (K.mul (K.add K.one δ) (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n)))) (K.mul δ (tr K l V w' l' e w n))) :
    O.le (K.mul (tr K l V w' l' e w n) (tr K l V w' l' e w n)) (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul c (sq K l V w' l' e w n))) := by
  have a := tr_le K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h1 hh n
  refine loss2 K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h0 h1 hh n c δ nc nδ1 hs ?_
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hδ) (O.mul_nonneg _ _ nδ (to_sub K O _ _ a))) ?_
  lib_ring
end

/-! ## the slice -/

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open FlatLoss (join)
open HolMove (kk)
open LargeCut (ws tr sq)

section
variable (n : Nat) (a b : Q) (P : List (Nat × Nat × Nat × Nat))

/-- the energy of the plaquettes -/
def df (z : Cf ratR n) : Q := ratR.add (cN ratR P.length) (ratR.neg (sm ratR (pl ratR (vl ratR n z)) P))
/-- large configurations -/
def big (d : Nat) (z : Cf ratR n) : Bool := LibIVTRoot.sgnQ (ratR.add (ratR.mul b (df n P z)) (ratR.neg (cN ratR (d + 1))))
/-- the weight of the small configurations -/
def sg (d : Nat) (z : Cf ratR n) : Q := cond (big n b P d z) ratR.zero ratR.one

theorem sg0 (d : Nat) (z : Cf ratR n) : ratO.le ratR.zero (sg n b P d z) := by
  unfold sg
  cases big n b P d z with
  | true => exact ratO.le_refl _
  | false => exact one_nn
theorem sg1 (d : Nat) (z : Cf ratR n) : ratO.le (sg n b P d z) ratR.one := by
  unfold sg
  cases big n b P d z with
  | true => exact one_nn
  | false => exact ratO.le_refl _

variable (L : List Nat) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))

include a0 b0 in
/-- the action at a pair with a large first member -/
theorem ax_cut (x y : Cf ratR n) (h : ratO.le (cN ratR (d + 1)) (ratR.mul b (df n P x))) :
    ratO.le (ratR.add (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) (cN ratR (d + 1))) (ratR.add (Mx a b L P) (Mx a b L P)) := by
  have ux := vl_un ratR n
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  obtain ⟨_, t2⟩ := TrunStep.smb (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) (fun l => wb _ (um _ _ (ux x l) (uq _ (ux y l)))) L
  obtain ⟨_, v2⟩ := TrunStep.smb (pl ratR (vl ratR n y)) (fun p => wb _ (um _ _ (um _ _ (um _ _ (ux y _) (ux y _)) (uq _ (ux y _))) (uq _ (ux y _)))) P
  have e : ax ratR a b L P n x y = ratR.add (ratR.mul a (sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) L)) (ratR.mul b (ratR.add (sm ratR (pl ratR (vl ratR n x)) P) (sm ratR (pl ratR (vl ratR n y)) P))) := rfl
  rw [e]
  unfold Mx
  unfold df at h
  generalize sm ratR (fun l => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) L = s1 at *
  generalize sm ratR (pl ratR (vl ratR n x)) P = s2 at *
  generalize sm ratR (pl ratR (vl ratR n y)) P = s3 at *
  generalize cN ratR L.length = z1 at *
  generalize cN ratR P.length = z2 at *
  generalize cN ratR (d + 1) = z3 at *
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 t2) (ratO.mul_nonneg _ _ b0 v2)) (to_sub ratR ratO _ _ h)) (by lib_ring)

include a0 b0 hN in
/-- **the kernel at a large configuration** -/
theorem ve_cut (x y : Cf ratR n) (h : ratO.le (cN ratR (d + 1)) (ratR.mul b (df n P x))) :
    ratO.le (ratR.mul (cN ratR (2 ^ d)) (Ve n a b L P (N + (d + 1)) x y)) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := by
  have c := ax_cut n a b P L a0 b0 d x y h
  obtain ⟨p, q⟩ := ax_bd n a b L P a0 b0 x y
  have e : Ve n a b L P (N + (d + 1)) x y = ExpGain.ex (N + (d + 1)) (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) := po_cof _ _ _
  rw [e]
  have c0 := B2Box.cN_nn ratR ratO one_nn (d + 1)
  have M2 := ratO.le_trans _ _ _ p q
  have hX : ratO.le (ratR.add (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) (ratR.add (ax ratR a b L P n x y) (Mx a b L P))) (cN ratR (N + 1)) := by
    refine ratO.le_trans _ _ _ ?_ hN
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q) (to_sub ratR ratO _ _ q)) (nn_add ratR ratO _ _ M2 M2)) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) (Mx a b L P)) _ = _
    generalize Mx a b L P = u
    generalize ax ratR a b L P n x y = v
    lib_ring
  exact ratO.le_trans _ _ _ (ExpGain.ex_gain _ p N d hX) (ex_mo _ _ _ (nn_add ratR ratO _ _ p c0) c)
end

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)

include a0 b0 hN w0 w11 η0 eη in
/-- **the kernel with the time links summed at a large configuration** -/
theorem wt_cut (x y : Cf ratR n) : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (sg n b P d x))) (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y))
    (ratR.mul η (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))) := by
  obtain ⟨p, q⟩ := ax_bd n a b L P a0 b0 x y
  have E0 := ratO.mul_nonneg _ _ η0 (ExpGain.ex_nn (N + (d + 1)) _ (ratO.le_trans _ _ _ p q))
  unfold sg
  cases e : big n b P d x with
  | false =>
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) E0
    show ratR.mul (ratR.add ratR.one (ratR.neg ratR.one)) _ = _
    lib_ring
  | true =>
    have h : ratO.le (cN ratR (d + 1)) (ratR.mul b (df n P x)) := of_cert ratR ratO _ _ _ (of_nn _ (LibIVTRoot.sgnQ_t _ e)) rfl
    have z : ratO.le (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) (ratR.mul η (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))) :=
      av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun g => by
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ExpProdTail.mul_le_l ratR ratO η η0 (ve_cut n a b P L a0 b0 N d hN x (ga v n s t g y) h))
        rw [← ratR.mul_assoc, ratR.mul_comm η, eη, ratR.one_mul])
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) z
    show ratR.mul (ratR.add ratR.one (ratR.neg ratR.zero)) _ = _
    lib_ring
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (k : Nat) (hE : 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)

/-- the point of the slice with the holonomies x, the other links y and the tree links 1 -/
def pt3 (x : Cf ratR j) (y : Cf ratR n) : Cf ratR (n + j + m) := join (n + j) m (cfG ratR m).on (join n j x y)
/-- the trace of the block at x, small fields only -/
def ts (x : Cf ratR j) : Q := tr ratR (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (ws ratR (wn w1 n) (fun y => sg (n + j + m) b P d (pt3 n j m x y))) (ln l1 n)
  (pt3 n j m x) (ws ratR (wn w1 (n + j + m)) (sg (n + j + m) b P d)) (k + k + 1)
/-- the sum of the squares of the block at x, small fields only -/
def ds (x : Cf ratR j) : Q := sq ratR (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (ws ratR (wn w1 n) (fun y => sg (n + j + m) b P d (pt3 n j m x y))) (ln l1 n)
  (pt3 n j m x) (ws ratR (wn w1 (n + j + m)) (sg (n + j + m) b P d)) (k + k + 1)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη in
/-- **the loss at one value of the holonomies from the loss of the small fields** -/
theorem one (c δ : Q) (nc : ratO.le ratR.zero c) (nδ : ratO.le ratR.zero (ratR.add ratR.one δ))
    (hs : ∀ x, ratO.le (ratR.mul (ts v n j m s t a b L P N d w1 l1 k x) (ts v n j m s t a b L P N d w1 l1 k x)) (ratR.mul c (ds v n j m s t a b L P N d w1 l1 k x)))
    (hδ : ∀ x, ratO.le (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)))) (ratR.mul δ (ts v n j m s t a b L P N d w1 l1 k x))) :
    OneHol v n j m s t a b L P N (d + 1) w1 l1 k (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) c) := fun x => by
  have sy := (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + (d + 1)) w1 l1 w0 w11 E hq hE hE' 0).1
  have cut := wt_cut (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 w11 η η0 eη
  have W0 : ∀ p q, ratO.le ratR.zero (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 p q) := fun p q => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ∀ p q, ratO.le (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 p q) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := fun p q =>
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd (n + j + m) a b L P a0 b0 (N + (d + 1)) p (ga v (n + j + m) s t h q)).2)
  have r := loss2 ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (sg (n + j + m) b P d) (wn_nn w1 w0 _) W0
    (sg0 (n + j + m) b P d) (sg1 (n + j + m) b P d) (wn_one w1 l1 w11 _) _ η (ratO.le_trans _ _ _ (W0 (cfG ratR _).on (cfG ratR _).on) (WK _ _)) WK η0
    (fun p z => by
      have q := cut z p
      have q' : Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 p z = Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 z p := sy p z
      rw [q']
      exact q)
    (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (wn_one w1 l1 w11 n) (pt3 n j m x) (fun y => sg (n + j + m) b P d (pt3 n j m x y))
    (fun y => sg0 _ _ _ _ _) (fun y => sg1 _ _ _ _ _) (fun y z => cut (pt3 n j m x y) z) (k + k + 1) c δ nc nδ (hs x) (hδ x)
  exact ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm)

include hL hP a0 b0 hN w0 w11 hq hE hE' η0 eη in
/-- **the loss at one value of the holonomies x from the loss of the small fields at x**, with the condition on the numbers for the trace at x -/
theorem at_x (c δ : Q) (nc : ratO.le ratR.zero c) (nδ : ratO.le ratR.zero δ) (x : Cf ratR j)
    (hs : ratO.le (ratR.mul (ts v n j m s t a b L P N d w1 l1 k x) (ts v n j m s t a b L P N d w1 l1 k x)) (ratR.mul c (ds v n j m s t a b L P N d w1 l1 k x)))
    (hδ : ratO.le (ratR.mul (ratR.add ratR.one δ) (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))))) (ratR.mul δ (tb v n j m s t a b L P N (d + 1) w1 l1 k x))) :
    ratO.le (ratR.mul (tb v n j m s t a b L P N (d + 1) w1 l1 k x) (tb v n j m s t a b L P N (d + 1) w1 l1 k x))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) c) (BlockMove.hb v n j m s t a b L P N (d + 1) w1 l1 k x x)) := by
  have sy := (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 (N + (d + 1)) w1 l1 w0 w11 E hq hE hE' 0).1
  have cut := wt_cut (n + j + m) v s t a b L P a0 b0 N d hN w1 l1 w0 w11 η η0 eη
  have W0 : ∀ p q, ratO.le ratR.zero (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 p q) := fun p q => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ∀ p q, ratO.le (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 p q) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) := fun p q =>
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd (n + j + m) a b L P a0 b0 (N + (d + 1)) p (ga v (n + j + m) s t h q)).2)
  have r := loss3 ratR ratO (wn w1 (n + j + m)) (ln l1 (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) (sg (n + j + m) b P d) (wn_nn w1 w0 _) W0
    (sg0 (n + j + m) b P d) (sg1 (n + j + m) b P d) (wn_one w1 l1 w11 _) _ η (ratO.le_trans _ _ _ (W0 (cfG ratR _).on (cfG ratR _).on) (WK _ _)) WK η0
    (fun p z => by
      have q := cut z p
      have q' : Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 p z = Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1 z p := sy p z
      rw [q']
      exact q)
    (wn w1 n) (ln l1 n) (wn_nn w1 w0 n) (wn_one w1 l1 w11 n) (pt3 n j m x) (fun y => sg (n + j + m) b P d (pt3 n j m x y))
    (fun y => sg0 _ _ _ _ _) (fun y => sg1 _ _ _ _ _) (fun y z => cut (pt3 n j m x y) z) (k + k + 1) c δ nc nδ (nn_add ratR ratO _ _ one_nn nδ) hs hδ
  exact ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm)
end

end SliceCut

#print axioms SliceCut.end_le
#print axioms SliceCut.loss2
#print axioms SliceCut.ve_cut
#print axioms SliceCut.wt_cut
#print axioms SliceCut.one
#print axioms SliceCut.tr_le
#print axioms SliceCut.loss3
#print axioms SliceCut.at_x
