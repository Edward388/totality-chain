/-
  ym/LargeCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47g): the paths through large fields are dropped.
  0 ≤ g ≤ 1 is the weight of the small fields, V ≥ 0 a kernel with V ≤ K₀, w a probability weight, and (1 − g(z)) V(x,z) ≤ η K₀.
    split     V^T_w = V^T_(g w) + rem, exactly: rem is the sum over the paths by the first large intermediate point
    rem_le    **0 ≤ rem ≤ n η K₀^(n+1)** for the power with n + 1 steps
    loss      **if t₁² ≤ c D₁ for the small fields and n η K₀^(n+1) ≤ δ t₁ then t² ≤ (1 + δ)² c D**, t the trace of a block and D the
              sum of its squares
  The end points of the paths are not cut.  With η = exp(−β θ²) and t₁ at least a power of the coupling to the number of variables times T
  this can be used only for boxes small compared with a power of the coupling (an estimate).
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.HolMove
import ym.PlaqMove

namespace LargeCut

open YMChain UVRec GaussSum CellLoss PathShift CubeMono
open SU2Char (cN)
open HolMove (kk kk_nn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P B : Type} (w : P → R) (l : List P) (V : P → P → R) (g : P → R)

/-- the weight of the small fields -/
def ws (z : P) : R := K.mul (g z) (w z)

/-- the paths with a large intermediate point -/
def rem : Nat → P → P → R
  | 0, _, _ => K.zero
  | n + 1, x, y => K.add (I K w l (fun z => K.mul (K.mul (K.add K.one (K.neg (g z))) (V x z)) (pow K w V l n z y))) (I K w l (fun z => K.mul (g z) (K.mul (V x z) (rem n z y))))

theorem ws_I (f : P → R) : I K (ws K w g) l f = I K w l (fun z => K.mul (g z) (f z)) := sm_cg K _ _ (fun z => by
  show K.mul (K.mul (g z) (w z)) (f z) = K.mul (w z) (K.mul (g z) (f z))
  lib_ring) l

/-- **the paths are divided** -/
theorem split : ∀ n x y, pow K w V l n x y = K.add (pow K (ws K w g) V l n x y) (rem K w l V g n x y)
  | 0, x, y => by
    show V x y = K.add (V x y) K.zero
    lib_ring
  | n + 1, x, y => by
    have e1 : pow K (ws K w g) V l (n + 1) x y = I K w l (fun z => K.mul (g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) := ws_I K w l g _
    rw [e1]
    show I K w l (fun z => K.mul (V x z) (pow K w V l n z y)) = K.add _ (K.add _ _)
    rw [← I_ad, ← I_ad]
    refine I_cg K w l _ _ (fun z => ?_)
    rw [split n z y]
    generalize pow K (ws K w g) V l n z y = p
    generalize rem K w l V g n z y = q
    generalize V x z = r
    generalize g z = s
    lib_ring

variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g0 : ∀ z, O.le K.zero (g z)) (g1 : ∀ z, O.le (g z) K.one)

include w0 V0 g0 g1 in
theorem rem_nn : ∀ n x y, O.le K.zero (rem K w l V g n x y)
  | 0, _, _ => O.le_refl _
  | n + 1, x, y => nn_add K O _ _
    (I_nn K O w l w0 _ (fun z => O.mul_nonneg _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (g1 z)) (V0 x z)) (pow_nn K O w V l w0 V0 n z y)))
    (I_nn K O w l w0 _ (fun z => O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (V0 x z) (rem_nn n z y))))

/-- the average of a constant -/
theorem av_c (W1 : sm K w l = K.one) (c : R) : I K w l (fun _ => c) = c := by
  have e : I K w l (fun _ => K.mul c K.one) = K.mul c (I K w l (fun _ => K.one)) := I_c K w l c _
  have e1 : I K w l (fun _ => K.one) = K.one := (sm_cg K _ _ (fun x => by rw [K.mul_comm, K.one_mul]) l).trans W1
  rw [e1] at e
  have e2 : K.mul c K.one = c := by rw [K.mul_comm, K.one_mul]
  rw [e2] at e
  exact e

variable (W1 : sm K w l = K.one) (K0 η : R) (nK : O.le K.zero K0) (VK : ∀ x y, O.le (V x y) K0) (nη : O.le K.zero η)
  (hl : ∀ x z, O.le (K.mul (K.add K.one (K.neg (g z))) (V x z)) (K.mul η K0))

include w0 V0 W1 nK VK in
theorem pow_le : ∀ n x y, O.le (pow K w V l n x y) (kk K K0 n)
  | 0, x, y => VK x y
  | n + 1, x, y => by
    refine O.le_trans _ _ _ (I_mo K O w l w0 _ (fun _ => K.mul K0 (kk K K0 n)) (fun z => ?_)) (TripleE.le_of_eq' K O _ _ (av_c K w l W1 _))
    exact PlaqMove.mul_sq K O _ _ _ _ (V0 x z) (kk_nn K O K0 nK n) (VK x z) (pow_le n z y)

include w0 V0 g0 g1 W1 nK VK nη hl in
/-- **the paths with a large point** -/
theorem rem_le : ∀ n x y, O.le (rem K w l V g n x y) (K.mul (cN K n) (K.mul η (kk K K0 n)))
  | 0, x, y => TripleE.le_of_eq' K O _ _ (by
    show K.zero = K.mul K.zero (K.mul η K0)
    lib_ring)
  | n + 1, x, y => by
    have k0 := kk_nn K O K0 nK n
    have a : O.le (I K w l (fun z => K.mul (K.mul (K.add K.one (K.neg (g z))) (V x z)) (pow K w V l n z y))) (K.mul (K.mul η K0) (kk K K0 n)) := by
      refine O.le_trans _ _ _ (I_mo K O w l w0 _ (fun _ => K.mul (K.mul η K0) (kk K K0 n)) (fun z => ?_)) (TripleE.le_of_eq' K O _ _ (av_c K w l W1 _))
      exact PlaqMove.mul_sq K O _ _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (g1 z)) (V0 x z)) k0 (hl x z) (pow_le K O w l V w0 V0 W1 K0 nK VK n z y)
    have b : O.le (I K w l (fun z => K.mul (g z) (K.mul (V x z) (rem K w l V g n z y)))) (K.mul K0 (K.mul (cN K n) (K.mul η (kk K K0 n)))) := by
      refine O.le_trans _ _ _ (I_mo K O w l w0 _ (fun _ => K.mul K0 (K.mul (cN K n) (K.mul η (kk K K0 n)))) (fun z => ?_)) (TripleE.le_of_eq' K O _ _ (av_c K w l W1 _))
      have r0 := rem_nn K O w l V g w0 V0 g0 g1 n z y
      have i := rem_le n z y
      have c := PlaqMove.mul_sq K O _ _ _ _ (V0 x z) (O.le_trans _ _ _ r0 i) (VK x z) i
      have d := O.mul_nonneg _ _ (to_sub K O _ _ (g1 z)) (O.mul_nonneg _ _ (V0 x z) r0)
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ c) d) ?_
      generalize rem K w l V g n z y = p
      generalize V x z = q
      generalize g z = s
      generalize K.mul (cN K n) (K.mul η (kk K K0 n)) = u
      lib_ring
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ b)) ?_
    show K.add (K.mul (K.add K.one (cN K n)) (K.mul η (K.mul K0 (kk K K0 n)))) (K.neg (K.add (I K w l (fun z => K.mul (K.mul (K.add K.one (K.neg (g z))) (V x z)) (pow K w V l n z y))) (I K w l (fun z => K.mul (g z) (K.mul (V x z) (rem K w l V g n z y)))))) = _
    generalize I K w l (fun z => K.mul (K.mul (K.add K.one (K.neg (g z))) (V x z)) (pow K w V l n z y)) = p
    generalize I K w l (fun z => K.mul (g z) (K.mul (V x z) (rem K w l V g n z y))) = q
    generalize cN K n = c
    generalize kk K K0 n = k
    lib_ring

/-! ## the loss of a block -/

variable (w' : B → R) (l' : List B) (w0' : ∀ y, O.le K.zero (w' y)) (W1' : sm K w' l' = K.one) (e : B → P)

/-- the trace of a block of the power -/
def tr (u : P → R) (n : Nat) : R := I K w' l' (fun y => pow K u V l n (e y) (e y))
/-- the sum of the squares of a block of the power -/
def sq (u : P → R) (n : Nat) : R := I K w' l' (fun y => I K w' l' (fun y' => K.mul (pow K u V l n (e y) (e y')) (pow K u V l n (e y) (e y'))))

include w0 V0 g0 g1 W1 nK VK nη hl w0' W1' in
/-- **the loss from the loss of the small fields** -/
theorem loss (n : Nat) (c δ : R) (nc : O.le K.zero c) (nδ : O.le K.zero (K.add K.one δ))
    (hs : O.le (K.mul (tr K l V w' l' e (ws K w g) n) (tr K l V w' l' e (ws K w g) n)) (K.mul c (sq K l V w' l' e (ws K w g) n)))
    (hδ : O.le (K.mul (cN K n) (K.mul η (kk K K0 n))) (K.mul δ (tr K l V w' l' e (ws K w g) n))) :
    O.le (K.mul (tr K l V w' l' e w n) (tr K l V w' l' e w n)) (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul c (sq K l V w' l' e w n))) := by
  have u0 : ∀ z, O.le K.zero (ws K w g z) := fun z => O.mul_nonneg _ _ (g0 z) (w0 z)
  have p0 := pow_nn K O w V l w0 V0 n
  have q0 := pow_nn K O (ws K w g) V l u0 V0 n
  have le : ∀ x y, O.le (pow K (ws K w g) V l n x y) (pow K w V l n x y) := fun x y => of_cert K O _ _ _ (rem_nn K O w l V g w0 V0 g0 g1 n x y) (by
    rw [split K w l V g n x y]
    generalize pow K (ws K w g) V l n x y = p
    generalize rem K w l V g n x y = q
    lib_ring)
  have a : O.le (tr K l V w' l' e w n) (K.add (tr K l V w' l' e (ws K w g) n) (K.mul (cN K n) (K.mul η (kk K K0 n)))) := by
    have i := I_mo K O w' l' w0' (fun y => pow K w V l n (e y) (e y)) (fun y => K.add (pow K (ws K w g) V l n (e y) (e y)) (K.mul (cN K n) (K.mul η (kk K K0 n)))) (fun y => by
      rw [split K w l V g n]
      refine of_cert K O _ _ _ (to_sub K O _ _ (rem_le K O w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl n (e y) (e y))) ?_
      generalize pow K (ws K w g) V l n (e y) (e y) = p
      generalize rem K w l V g n (e y) (e y) = q
      lib_ring)
    rw [I_ad, av_c K w' l' W1'] at i
    exact i
  have t0 : O.le K.zero (tr K l V w' l' e w n) := I_nn K O w' l' w0' _ (fun y => p0 _ _)
  have b : O.le (tr K l V w' l' e w n) (K.mul (K.add K.one δ) (tr K l V w' l' e (ws K w g) n)) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ hδ)) ?_
    lib_ring
  have d : O.le (sq K l V w' l' e (ws K w g) n) (sq K l V w' l' e w n) := I_mo K O w' l' w0' _ _ (fun y => I_mo K O w' l' w0' _ _ (fun y' => PlaqMove.mul_sq K O _ _ _ _ (q0 _ _) (p0 _ _) (le _ _) (le _ _)))
  have s := PlaqMove.mul_sq K O _ _ _ _ t0 (O.le_trans _ _ _ t0 b) b b
  have dd := O.mul_nonneg _ _ nδ nδ
  have s1 := O.mul_nonneg _ _ dd (to_sub K O _ _ hs)
  have s2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ dd nc) (to_sub K O _ _ d)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ s) (nn_add K O _ _ s1 s2)) ?_
  lib_ring

end LargeCut

#print axioms LargeCut.split
#print axioms LargeCut.rem_le
#print axioms LargeCut.loss
