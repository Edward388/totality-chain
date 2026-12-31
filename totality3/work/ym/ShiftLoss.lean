/-
  ym/ShiftLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-6b): the loss of the small fields may be taken with
  two thresholds.
  As in ym/SliceCut: V ≥ 0 a kernel, w, w' probability weights, 0 ≤ g, h ≤ 1 the weights of the small fields, t the trace of a block and D
  the sum of its squares.
    sq_le     D for the weights g', h' (0 ≤ g', h' ≤ 1) is at most D without weights
    loss_d    SliceCut.loss2 with any number D' ≤ D in place of the sum of the squares of the small fields
    loss_two  **if t_(g,h)² ≤ c D_(g',h') and (n + 1) η K₀^(n+1) ≤ δ t_(g,h) then t² ≤ (1 + δ)² c D**, for any second pair g', h'
  So the paths moved out of the set of the small fields (ym/ShiftCut: to the doubled threshold) may be counted on the right.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.SliceCut

namespace ShiftLoss

open YMChain UVRec GaussSum CellLoss PathShift CubeMono LargeCut
open SU2Char (cN)
open HolMove (kk kk_nn)

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P B : Type} (w : P → R) (l : List P) (V : P → P → R) (g : P → R)
variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g0 : ∀ z, O.le K.zero (g z)) (g1 : ∀ z, O.le (g z) K.one)
variable (w' : B → R) (l' : List B) (w0' : ∀ y, O.le K.zero (w' y)) (e : B → P)
  (h : B → R) (h0 : ∀ y, O.le K.zero (h y)) (h1 : ∀ y, O.le (h y) K.one)

include w0 V0 g0 g1 w0' h0 h1 in
/-- the sum of the squares with weights is at most that without -/
theorem sq_le (n : Nat) : O.le (sq K l V (ws K w' h) l' e (ws K w g) n) (sq K l V w' l' e w n) := by
  have u0 : ∀ z, O.le K.zero (ws K w g z) := fun z => O.mul_nonneg _ _ (g0 z) (w0 z)
  have p0 := pow_nn K O w V l w0 V0 n
  have q0 := pow_nn K O (ws K w g) V l u0 V0 n
  have r0 := rem_nn K O w l V g w0 V0 g0 g1 n
  have le : ∀ x y, O.le (pow K (ws K w g) V l n x y) (pow K w V l n x y) := fun x y => of_cert K O _ _ _ (r0 x y) (by
    rw [split K w l V g n x y]
    generalize pow K (ws K w g) V l n x y = p
    generalize rem K w l V g n x y = q
    lib_ring)
  have dr : ∀ f f' : B → R, (∀ y, O.le K.zero (f y)) → (∀ y, O.le (f y) (f' y)) → O.le (I K (ws K w' h) l' f) (I K w' l' f') := fun f f' f0 ff => by
    rw [ws_I]
    refine I_mo K O w' l' w0' _ _ (fun y => ?_)
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (ff y)) (O.mul_nonneg _ _ (to_sub K O _ _ (h1 y)) (f0 y))) ?_
    generalize f y = p
    generalize f' y = q
    generalize h y = r
    lib_ring
  have wh0 : ∀ y, O.le K.zero (ws K w' h y) := fun y => O.mul_nonneg _ _ (h0 y) (w0' y)
  exact dr _ _ (fun y => I_nn K O _ l' wh0 _ (fun y' => TwistGap.sq0 K O _)) (fun y => dr _ _ (fun y' => TwistGap.sq0 K O _) (fun y' => PlaqMove.mul_sq K O _ _ _ _ (q0 _ _) (p0 _ _) (le _ _) (le _ _)))
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P B : Type} (w : P → R) (l : List P) (V : P → P → R) (g : P → R)
variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g0 : ∀ z, O.le K.zero (g z)) (g1 : ∀ z, O.le (g z) K.one)
variable (W1 : sm K w l = K.one) (K0 η : R) (nK : O.le K.zero K0) (VK : ∀ x y, O.le (V x y) K0) (nη : O.le K.zero η)
  (hl : ∀ x z, O.le (K.mul (K.add K.one (K.neg (g z))) (V x z)) (K.mul η K0))
variable (w' : B → R) (l' : List B) (w0' : ∀ y, O.le K.zero (w' y)) (W1' : sm K w' l' = K.one) (e : B → P)
  (h : B → R) (h0 : ∀ y, O.le K.zero (h y)) (h1 : ∀ y, O.le (h y) K.one) (hh : ∀ y z, O.le (K.mul (K.add K.one (K.neg (h y))) (V (e y) z)) (K.mul η K0))

include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' h1 hh in
/-- the loss with a number D' below the sum of the squares -/
theorem loss_d (n : Nat) (c δ D' : R) (nc : O.le K.zero c) (nδ : O.le K.zero (K.add K.one δ)) (hD : O.le D' (sq K l V w' l' e w n))
    (hs : O.le (K.mul (tr K l V (ws K w' h) l' e (ws K w g) n) (tr K l V (ws K w' h) l' e (ws K w g) n)) (K.mul c D'))
    (hδ : O.le (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n))) (K.mul δ (tr K l V (ws K w' h) l' e (ws K w g) n))) :
    O.le (K.mul (tr K l V w' l' e w n) (tr K l V w' l' e w n)) (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul c (sq K l V w' l' e w n))) := by
  have p0 := pow_nn K O w V l w0 V0 n
  have a := SliceCut.tr_le K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h1 hh n
  have t0 : O.le K.zero (tr K l V w' l' e w n) := I_nn K O w' l' w0' _ (fun y => p0 _ _)
  have b : O.le (tr K l V w' l' e w n) (K.mul (K.add K.one δ) (tr K l V (ws K w' h) l' e (ws K w g) n)) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ hδ)) ?_
    lib_ring
  have s := PlaqMove.mul_sq K O _ _ _ _ t0 (O.le_trans _ _ _ t0 b) b b
  have dd := O.mul_nonneg _ _ nδ nδ
  have s1 := O.mul_nonneg _ _ dd (to_sub K O _ _ hs)
  have s2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ dd nc) (to_sub K O _ _ hD)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ s) (nn_add K O _ _ s1 s2)) ?_
  lib_ring

variable (g' : P → R) (g0' : ∀ z, O.le K.zero (g' z)) (g1' : ∀ z, O.le (g' z) K.one) (h' : B → R) (h0' : ∀ y, O.le K.zero (h' y)) (h1' : ∀ y, O.le (h' y) K.one)

include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' h1 hh g0' g1' h0' h1' in
/-- **the loss from the loss of the small fields with two thresholds** -/
theorem loss_two (n : Nat) (c δ : R) (nc : O.le K.zero c) (nδ : O.le K.zero (K.add K.one δ))
    (hs : O.le (K.mul (tr K l V (ws K w' h) l' e (ws K w g) n) (tr K l V (ws K w' h) l' e (ws K w g) n)) (K.mul c (sq K l V (ws K w' h') l' e (ws K w g') n)))
    (hδ : O.le (K.mul (cN K (n + 1)) (K.mul η (kk K K0 n))) (K.mul δ (tr K l V (ws K w' h) l' e (ws K w g) n))) :
    O.le (K.mul (tr K l V w' l' e w n) (tr K l V w' l' e w n)) (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul c (sq K l V w' l' e w n))) :=
  loss_d K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w' l' w0' W1' e h h1 hh n c δ _ nc nδ
    (sq_le K O w l V g' w0 V0 g0' g1' w' l' w0' e h' h0' h1' n) hs hδ
end

end ShiftLoss

#print axioms ShiftLoss.sq_le
#print axioms ShiftLoss.loss_d
#print axioms ShiftLoss.loss_two
