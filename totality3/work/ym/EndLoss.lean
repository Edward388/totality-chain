/-
  ym/EndLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8a): the loss of a block with the weight of the small
  fields at one point only.
  V is a kernel with V ≤ K₀, g a weight with 0 ≤ g ≤ 1 and (1 − g(x)) V(x, z) ≤ η K₀ (ym/PolySg for the slice), p = V^(n+1) its power,
  t = Σ_y w'(y) p(e y, e y) the trace over a block and D = Σ_y Σ_y' w' w' p(e y, e y')² its sum of squares.
    leak      (1 − g(x)) p(x, y) ≤ η K₀^(n+2)
    end_cs    (Σ_y w' g p(e y, e y))² ≤ (Σ_y w' g(e y)) Σ_y w' p(e y, e y)²
    end_loss  **B t² ≤ (1 + δ)² S κ D**, S = Σ_y w'(y) g(e y) the volume of the small fields, when B p(e y, e y)² ≤ κ Σ_y' w' p(e y, e y')²
              at every y (one end moved in a ball, ym/BallLoss and ym/BlockMove) and (1 + δ) η K₀^(n+2) ≤ δ t
  The intermediate points and the sum of squares carry no weight, so no invariance of sums with a weight is needed: this is shorter than the
  way through ym/HolCut and ym/CutEnd.  The volume S is not bounded here.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.LargeCut
import ym.HolMove

namespace EndLoss

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono
open HolMove (kk kk_nn cs_r)
open LargeCut (pow_le)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P B : Type} (w : P → R) (l : List P) (V : P → P → R) (g : P → R)

section
variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g1 : ∀ z, O.le (g z) K.one)
  (W1 : sm K w l = K.one) (K0 η : R) (nK : O.le K.zero K0) (VK : ∀ x y, O.le (V x y) K0) (nη : O.le K.zero η)
  (hl : ∀ x z, O.le (K.mul (K.add K.one (K.neg (g x))) (V x z)) (K.mul η K0))

include w0 V0 W1 nK VK nη hl in
/-- **a large field at the first point** -/
theorem leak (n : Nat) (x y : P) : O.le (K.mul (K.add K.one (K.neg (g x))) (pow K w V l (n + 1) x y)) (K.mul η (kk K K0 (n + 1))) := by
  have Q := pow_nn K O w V l w0 V0 n
  have A := O.mul_nonneg _ _ nη nK
  have s : O.le (sm K (fun z => K.mul (K.add K.one (K.neg (g x))) (K.mul (w z) (K.mul (V x z) (pow K w V l n z y)))) l) (sm K (fun z => K.mul (K.mul η (K.mul K0 (kk K K0 n))) (w z)) l) :=
    sm_mo K O _ _ l (fun z _ => by
      have a := to_sub K O _ _ (hl x z)
      have b := to_sub K O _ _ (pow_le K O w l V w0 V0 W1 K0 nK VK n z y)
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 z) (nn_add K O _ _ (O.mul_nonneg _ _ a (Q z y)) (O.mul_nonneg _ _ A b))) ?_
      generalize pow K w V l n z y = p
      generalize kk K K0 n = k
      generalize V x z = v
      generalize g x = h
      generalize w z = u
      lib_ring)
  rw [sm_sc, sm_sc, W1] at s
  refine O.le_trans _ _ _ s (of_cert K O _ _ _ (O.le_refl K.zero) ?_)
  show K.add (K.mul η (K.mul K0 (kk K K0 n))) (K.neg (K.mul (K.mul η (K.mul K0 (kk K K0 n))) K.one)) = K.zero
  generalize kk K K0 n = k
  lib_ring
end

section
variable (w' : B → R) (l' : List B) (w0' : ∀ y, O.le K.zero (w' y)) (e : B → P) (p : P → P → R)
  (g0 : ∀ z, O.le K.zero (g z)) (g1 : ∀ z, O.le (g z) K.one)

include w0' g0 g1 in
/-- **the volume of the small fields** -/
theorem end_cs (rt : Rt K O) (h1 : O.le K.zero K.one) (p0 : ∀ x y, O.le K.zero (p x y)) :
    O.le (K.mul (sm K (fun y => K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) l') (sm K (fun y => K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) l'))
      (K.mul (sm K (fun y => K.mul (w' y) (g (e y))) l') (sm K (fun y => K.mul (w' y) (K.mul (p (e y) (e y)) (p (e y) (e y)))) l')) := by
  have c := cs_r K O rt h1 K.one h1 (fun y => K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) (fun y => K.mul (w' y) (g (e y))) (fun y => K.mul (w' y) (K.mul (p (e y) (e y)) (p (e y) (e y))))
    (fun y => O.mul_nonneg _ _ (w0' y) (O.mul_nonneg _ _ (g0 _) (p0 _ _))) (fun y => O.mul_nonneg _ _ (w0' y) (g0 _)) (fun y => O.mul_nonneg _ _ (w0' y) (TwistGap.sq0 K O _)) (fun y => by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w' y)) (TwistGap.sq0 K O (p (e y) (e y)))) (O.mul_nonneg _ _ (g0 (e y)) (to_sub K O _ _ (g1 (e y))))) ?_
      show K.add (K.mul K.one (K.mul (K.mul (w' y) (g (e y))) (K.mul (w' y) (K.mul (p (e y) (e y)) (p (e y) (e y)))))) (K.neg (K.mul (K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) (K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))))) = _
      generalize p (e y) (e y) = q
      generalize g (e y) = h
      generalize w' y = u
      lib_ring) l'
  rw [K.one_mul] at c
  exact c

include w0' g0 g1 in
/-- **the loss of a block from the volume of its small fields** -/
theorem end_loss (rt : Rt K O) (h1 : O.le K.zero K.one) (p0 : ∀ x y, O.le K.zero (p x y)) (Bv κ δ r : R) (B0 : O.le K.zero Bv) (δ0 : O.le K.zero δ)
    (hb : ∀ y, O.le (K.mul Bv (K.mul (p (e y) (e y)) (p (e y) (e y)))) (K.mul κ (sm K (fun y' => K.mul (w' y') (K.mul (p (e y) (e y')) (p (e y) (e y')))) l')))
    (W1' : sm K w' l' = K.one) (hr : ∀ y, O.le (K.mul (K.add K.one (K.neg (g (e y)))) (p (e y) (e y))) r)
    (hδ : O.le (K.mul (K.add K.one δ) r) (K.mul δ (sm K (fun y => K.mul (w' y) (p (e y) (e y))) l'))) :
    O.le (K.mul Bv (K.mul (sm K (fun y => K.mul (w' y) (p (e y) (e y))) l') (sm K (fun y => K.mul (w' y) (p (e y) (e y))) l')))
      (K.mul (K.mul (K.add K.one δ) (K.add K.one δ)) (K.mul (sm K (fun y => K.mul (w' y) (g (e y))) l') (K.mul κ
        (sm K (fun y => K.mul (w' y) (sm K (fun y' => K.mul (w' y') (K.mul (p (e y) (e y')) (p (e y) (e y')))) l')) l')))) := by
  have d1 := nn_add K O _ _ h1 δ0
  have cs := end_cs K O g w' l' w0' e p g0 g1 rt h1 p0
  have T0 : O.le K.zero (sm K (fun y => K.mul (w' y) (p (e y) (e y))) l') := sm_nn K O _ l' (fun y _ => O.mul_nonneg _ _ (w0' y) (p0 _ _))
  have S0 : O.le K.zero (sm K (fun y => K.mul (w' y) (g (e y))) l') := sm_nn K O _ l' (fun y _ => O.mul_nonneg _ _ (w0' y) (g0 _))
  -- the trace without the large fields
  have tg : O.le (sm K (fun y => K.mul (w' y) (p (e y) (e y))) l') (K.add (sm K (fun y => K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) l') r) := by
    have s := sm_mo K O (fun y => K.mul (w' y) (p (e y) (e y))) (fun y => K.add (K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) (K.mul r (w' y))) l' (fun y _ => by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0' y) (to_sub K O _ _ (hr y))) ?_
      generalize p (e y) (e y) = q
      generalize g (e y) = h
      generalize w' y = u
      lib_ring)
    rw [sm_ad, sm_sc, W1'] at s
    refine O.le_trans _ _ _ s (of_cert K O _ _ _ (O.le_refl K.zero) ?_)
    lib_ring
  -- the squares at the points
  have sq : O.le (K.mul Bv (sm K (fun y => K.mul (w' y) (K.mul (p (e y) (e y)) (p (e y) (e y)))) l'))
      (K.mul κ (sm K (fun y => K.mul (w' y) (sm K (fun y' => K.mul (w' y') (K.mul (p (e y) (e y')) (p (e y) (e y')))) l')) l')) := by
    rw [← sm_sc, ← sm_sc]
    refine sm_mo K O _ _ l' (fun y _ => ?_)
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0' y) (to_sub K O _ _ (hb y))) ?_
    generalize sm K (fun y' => K.mul (w' y') (K.mul (p (e y) (e y')) (p (e y) (e y')))) l' = z
    generalize p (e y) (e y) = q
    generalize w' y = u
    lib_ring
  generalize sm K (fun y => K.mul (w' y) (sm K (fun y' => K.mul (w' y') (K.mul (p (e y) (e y')) (p (e y) (e y')))) l')) l' = D at sq ⊢
  generalize sm K (fun y => K.mul (w' y) (K.mul (p (e y) (e y)) (p (e y) (e y)))) l' = Z at sq cs
  generalize sm K (fun y => K.mul (w' y) (K.mul (g (e y)) (p (e y) (e y)))) l' = tt at tg cs
  generalize sm K (fun y => K.mul (w' y) (p (e y) (e y))) l' = t at tg hδ T0 ⊢
  generalize sm K (fun y => K.mul (w' y) (g (e y))) l' = S at cs S0 ⊢
  have h : O.le t (K.mul (K.add K.one δ) tt) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ d1 (to_sub K O _ _ tg)) (to_sub K O _ _ hδ)) ?_
    lib_ring
  have h2 := PlaqMove.mul_sq K O _ _ _ _ T0 (O.le_trans _ _ _ T0 h) h h
  have dd := O.mul_nonneg _ _ d1 d1
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ B0 (to_sub K O _ _ h2)) (O.mul_nonneg _ _ dd (nn_add K O _ _ (O.mul_nonneg _ _ B0 (to_sub K O _ _ cs)) (O.mul_nonneg _ _ S0 (to_sub K O _ _ sq))))) ?_
  lib_ring
end

end EndLoss

#print axioms EndLoss.leak
#print axioms EndLoss.end_cs
#print axioms EndLoss.end_loss
