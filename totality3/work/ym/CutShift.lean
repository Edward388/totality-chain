/-
  ym/CutShift — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-6d): moving a path to both sides for the powers of a
  kernel with a cut.
  As in ym/PathShift, a_t and b_t are maps of the points which keep the weighted sum.  The intermediate points of the paths carry a weight
  g ≥ 0 on the left and a weight g' ≥ 0 on the right, with g(z) ≤ g'(a_t z) and g(z) ≤ g'(b_t z).
    shiftw    **if c_t V(x,y)² ≤ V(a_t x, a_{t+1} y) V(b_t x, b_{t+1} y) for every step, then
              (∏ c_t) V_g^T(x,y)² ≤ V_g'^T(a_0 x, a_T y) V_g'^T(b_0 x, b_T y)**
  For the indicator g of the small fields of the threshold d and g' of the threshold 2 d + 3 the condition on the weights is
  ShiftCut.small_move.  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.LargeCut

namespace CutShift

open YMChain QBinom UVRec GaussSum CellLoss PathShift
open LargeCut (ws)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (V : A → A → R) (l : List A)

/-- **moving a path of a cut kernel to both sides** -/
theorem shiftw (rt : Rt K O) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (g g' : A → R) (g0 : ∀ z, O.le K.zero (g z)) (g0' : ∀ z, O.le K.zero (g' z))
    (a b : Nat → A → A) (c : Nat → R) (c0 : ∀ t, O.le K.zero (c t))
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (b t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ga : ∀ t z, O.le (g z) (g' (a t z))) (gb : ∀ t z, O.le (g z) (g' (b t z)))
    (h : ∀ t x y, O.le (K.mul (c t) (K.mul (V x y) (V x y))) (K.mul (V (a t x) (a (t + 1) y)) (V (b t x) (b (t + 1) y)))) : ∀ n t x y,
    O.le (K.mul (pc K c t n) (K.mul (pow K (ws K w g) V l n x y) (pow K (ws K w g) V l n x y)))
      (K.mul (pow K (ws K w g') V l n (a t x) (a (t + n + 1) y)) (pow K (ws K w g') V l n (b t x) (b (t + n + 1) y)))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    have u0 : ∀ z, O.le K.zero (ws K w g z) := fun z => O.mul_nonneg _ _ (g0 z) (w0 z)
    have u0' : ∀ z, O.le K.zero (ws K w g' z) := fun z => O.mul_nonneg _ _ (g0' z) (w0 z)
    have P := pow_nn K O (ws K w g) V l u0 V0 n
    have P' := pow_nn K O (ws K w g') V l u0' V0 n
    have side : ∀ (e : Nat → A → A), (∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (e t z))) l = sm K (fun z => K.mul (w z) (f z)) l) → (∀ t z, O.le (g z) (g' (e t z))) →
        O.le (sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (e t x) (e (t + 1) z)) (pow K (ws K w g') V l n (e (t + 1) z) (e (t + 1 + n + 1) y))))) l) (pow K (ws K w g') V l (n + 1) (e t x) (e (t + 1 + n + 1) y)) := fun e ie ge => by
      have s1 : O.le (sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (e t x) (e (t + 1) z)) (pow K (ws K w g') V l n (e (t + 1) z) (e (t + 1 + n + 1) y))))) l)
          (sm K (fun z => K.mul (w z) (K.mul (g' (e (t + 1) z)) (K.mul (V (e t x) (e (t + 1) z)) (pow K (ws K w g') V l n (e (t + 1) z) (e (t + 1 + n + 1) y))))) l) := sm_mo K O _ _ l (fun z _ => by
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (to_sub K O _ _ (ge (t + 1) z)) (O.mul_nonneg _ _ (V0 (e t x) (e (t + 1) z)) (P' (e (t + 1) z) (e (t + 1 + n + 1) y))))) ?_
        generalize (pow K (ws K w g') V l n (e (t + 1) z) (e (t + 1 + n + 1) y)) = pp
        generalize V (e t x) (e (t + 1) z) = vv
        generalize g' (e (t + 1) z) = g2
        generalize g z = g1
        generalize w z = u
        lib_ring)
      have s2 : sm K (fun z => K.mul (w z) (K.mul (g' (e (t + 1) z)) (K.mul (V (e t x) (e (t + 1) z)) (pow K (ws K w g') V l n (e (t + 1) z) (e (t + 1 + n + 1) y))))) l =
          sm K (fun z => K.mul (w z) (K.mul (g' z) (K.mul (V (e t x) z) (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y))))) l :=
        ie (t + 1) (fun z => K.mul (g' z) (K.mul (V (e t x) z) (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y))))
      have s3 : O.le (sm K (fun z => K.mul (w z) (K.mul (g' z) (K.mul (V (e t x) z) (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y))))) l)
          (sm K (fun z => K.mul (ws K w g' z) (K.mul (V (e t x) z) (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y)))) l) := sm_mo K O _ _ l (fun z _ => by
        refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
        show K.add (K.mul (K.mul (g' z) (w z)) (K.mul (V (e t x) z) (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y)))) (K.neg (K.mul (w z) (K.mul (g' z) (K.mul (V (e t x) z) (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y)))))) = K.zero
        generalize (pow K (ws K w g') V l n z (e (t + 1 + n + 1) y)) = pp
        generalize V (e t x) z = vv
        generalize g' z = g2
        generalize w z = u
        lib_ring)
      rw [s2] at s1
      exact O.le_trans _ _ _ s1 s3
    have tw : ∀ z, O.le (K.mul (K.mul (c t) (pc K c (t + 1) n)) (K.mul (K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) (K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y)))))
        (K.mul (K.mul (w z) (K.mul (g z) (K.mul (V (a t x) (a (t + 1) z)) (pow K (ws K w g') V l n (a (t + 1) z) (a (t + 1 + n + 1) y)))))
          (K.mul (w z) (K.mul (g z) (K.mul (V (b t x) (b (t + 1) z)) (pow K (ws K w g') V l n (b (t + 1) z) (b (t + 1 + n + 1) y)))))) := fun z => by
      have s := h t x z
      have i := shiftw rt w0 V0 g g' g0 g0' a b c c0 ia ib ga gb h n (t + 1) z y
      have p1 := O.mul_nonneg _ _ (V0 (a t x) (a (t + 1) z)) (V0 (b t x) (b (t + 1) z))
      have p2 := O.mul_nonneg _ _ (pc_nn K O c c0 n (t + 1)) (TwistGap.sq0 K O (pow K (ws K w g) V l n z y))
      generalize (pow K (ws K w g) V l n z y) = m at i p2 ⊢
      generalize (pow K (ws K w g') V l n (a (t + 1) z) (a (t + 1 + n + 1) y)) = ma at i ⊢
      generalize (pow K (ws K w g') V l n (b (t + 1) z) (b (t + 1 + n + 1) y)) = mb at i ⊢
      generalize V (a t x) (a (t + 1) z) = va at s p1 ⊢
      generalize V (b t x) (b (t + 1) z) = vb at s p1 ⊢
      generalize pc K c (t + 1) n = cc at i p2 ⊢
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w z)) (TwistGap.sq0 K O (g z)))
        (nn_add K O _ _ (O.mul_nonneg _ _ p1 (to_sub K O _ _ i)) (O.mul_nonneg _ _ (to_sub K O _ _ s) p2))) ?_
      show K.add _ (K.neg (K.mul (K.mul (c t) cc) (K.mul (K.mul (K.mul (g z) (w z)) (K.mul (V x z) m)) (K.mul (K.mul (g z) (w z)) (K.mul (V x z) m))))) = _
      generalize V x z = v
      generalize w z = u
      generalize g z = gg
      generalize c t = q
      lib_ring
    have ca := cs_ab K O rt (K.mul (c t) (pc K c (t + 1) n)) (O.mul_nonneg _ _ (c0 t) (pc_nn K O c c0 n (t + 1)))
      (fun z => K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (a t x) (a (t + 1) z)) (pow K (ws K w g') V l n (a (t + 1) z) (a (t + 1 + n + 1) y))))) (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (b t x) (b (t + 1) z)) (pow K (ws K w g') V l n (b (t + 1) z) (b (t + 1 + n + 1) y)))))
      (fun z => O.mul_nonneg _ _ (u0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _)))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (V0 _ _) (P' _ _))))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (V0 _ _) (P' _ _)))) tw l
    exact O.le_trans _ _ _ ca (PlaqMove.mul_sq K O _ _ _ _
      (sm_nn K O _ l (fun z _ => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (V0 _ _) (P' _ _)))))
      (pow_nn K O (ws K w g') V l u0' V0 (n + 1) _ _) (side a ia ga) (side b ib gb))

end CutShift

#print axioms CutShift.shiftw
