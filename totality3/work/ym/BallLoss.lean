/-
  ym/BallLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 14): the loss is at most 1/(cost × volume of a ball).
  V is a symmetric kernel on weighted points of total weight at most 1, H a list of displacements h with weights v_h, x ↦ x h and
  x ↦ x h⁻¹ two maps for every h, and a sum over the points is at least the sum over the ball x H.
    wcs       (Σ w g)² ≤ Σ w g² when Σ w ≤ 1
    ball      **if c V(x,x)² ≤ V(xh, x) V(xh⁻¹, x) for all x and h, then c |H| (tr V)² ≤ Σ w_x w_y V(x,y)²**, |H| = Σ v_h
    ball_pow  the same for the powers of a kernel, with the cost c from ym/PathShift
  Here no diagonal values at different points are compared, so the open statement PowOv of ym/CellLoss is not needed: what is left for the
  flat directions is the step condition of ym/PathShift for their kernel.  With displacements of size β^(−1/2) in d directions the volume
  is of order β^(−d/2) (an estimate, not proved here).  For all links together |H| is exponentially small in the volume.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.PathShift

namespace BallLoss

open YMChain QBinom UVRec GaussSum CellLoss PathShift

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A B : Type} (w : A → R) (l : List A)

theorem wcs (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (g : A → R) (g0 : ∀ z, O.le K.zero (g z)) :
    O.le (K.mul (sm K (fun z => K.mul (w z) (g z)) l) (sm K (fun z => K.mul (w z) (g z)) l)) (sm K (fun z => K.mul (w z) (K.mul (g z) (g z))) l) := by
  have q := fun z => O.mul_nonneg _ _ (w0 z) (TwistGap.sq0 K O (g z))
  have c := cs_ab K O rt K.one h1 (fun z => K.mul (w z) (g z)) w (fun z => K.mul (w z) (K.mul (g z) (g z))) (fun z => O.mul_nonneg _ _ (w0 z) (g0 z)) w0 q
    (fun z => of_cert K O _ _ _ (O.le_refl K.zero) (by lib_ring)) l
  have s := sm_nn K O (fun z => K.mul (w z) (K.mul (g z) (g z))) l (fun z _ => q z)
  have m := O.mul_nonneg _ _ (to_sub K O _ _ W) s
  rw [K.one_mul] at c
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ m ?_)
  generalize sm K (fun z => K.mul (w z) (K.mul (g z) (g z))) l = u
  lib_ring

variable (V : A → A → R) (sy : ∀ x y, V x y = V y x) (H : List B) (v : B → R) (p m : B → A → A)

include sy in
/-- **the loss and the volume of a ball** -/
theorem ball (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (V0 : ∀ x y, O.le K.zero (V x y)) (v0 : ∀ h, O.le K.zero (v h))
    (bp : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (p h x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (bm : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (m h x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (half : ∀ a b, O.le (K.add a a) (K.add b b) → O.le a b)
    (c : R) (c0 : O.le K.zero c) (hc : ∀ h x, O.le (K.mul c (K.mul (V x x) (V x x))) (K.mul (V (p h x) x) (V (m h x) x))) :
    O.le (K.mul (K.mul c (sm K v H)) (K.mul (tr K w V l) (tr K w V l))) (hs K w V l) := by
  -- one point
  have one : ∀ x, O.le (K.mul (sm K v H) (K.mul c (K.mul (V x x) (V x x)))) (sm K (fun y => K.mul (w y) (K.mul (V x y) (V x y))) l) := fun x => by
    refine half _ _ ?_
    have P := bp x (fun y => K.mul (V x y) (V x y)) (fun y => TwistGap.sq0 K O _)
    have M := bm x (fun y => K.mul (V x y) (V x y)) (fun y => TwistGap.sq0 K O _)
    have t : O.le (sm K (fun h => K.mul (K.add (K.mul c (K.mul (V x x) (V x x))) (K.mul c (K.mul (V x x) (V x x)))) (v h)) H)
        (sm K (fun h => K.add (K.mul (v h) (K.mul (V x (p h x)) (V x (p h x)))) (K.mul (v h) (K.mul (V x (m h x)) (V x (m h x))))) H) :=
      sm_mo K O _ _ H (fun h _ => by
        have e := to_sub K O _ _ (hc h x)
        rw [sy (p h x) x, sy (m h x) x] at e
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (v0 h) (nn_add K O _ _ (TwistGap.sq0 K O (K.add (V x (p h x)) (K.neg (V x (m h x))))) (nn_add K O _ _ e e))) ?_
        lib_ring)
    rw [sm_sc, sm_ad] at t
    refine O.le_trans _ _ _ (O.le_trans _ _ _ (of_cert K O _ _ _ (O.le_refl K.zero) ?_) t) (of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ P) (to_sub K O _ _ M)) ?_)
    · lib_ring
    · lib_ring
  have a := sm_mo K O (fun x => K.mul (K.mul c (sm K v H)) (K.mul (w x) (K.mul (V x x) (V x x)))) (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l) l (fun x _ => by
    have e : sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l = K.mul (w x) (sm K (fun y => K.mul (w y) (K.mul (V x y) (V x y))) l) := by
      rw [← sm_sc]
      exact sm_cg K _ _ (fun y => by lib_ring) l
    rw [e]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (one x))) ?_
    lib_ring)
  rw [sm_sc] at a
  have b := wcs K O w l rt h1 w0 W (fun x => V x x) (fun x => V0 x x)
  have vH := sm_nn K O v H (fun h _ => v0 h)
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 vH) (to_sub K O _ _ b)) ?_) a
  show _ = K.mul (K.mul c (sm K v H)) (K.add (sm K (fun z => K.mul (w z) (K.mul (V z z) (V z z))) l) (K.neg (K.mul (tr K w V l) (tr K w V l))))
  lib_ring

/-- **the powers of a kernel**: the displacement h is taken back in n + 1 steps, a h 0 = p h, a h (n+1) = id, each step at a cost;
the product of the costs is at least C -/
theorem ball_pow (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (V0 : ∀ x y, O.le K.zero (V x y)) (v0 : ∀ h, O.le K.zero (v h))
    (half : ∀ a b, O.le (K.add a a) (K.add b b) → O.le a b) (n : Nat) (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (a b : B → Nat → A → A) (c : B → Nat → R) (c0 : ∀ h t, O.le K.zero (c h t))
    (bp : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (a h 0 x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (bm : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (b h 0 x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (ia : ∀ h t (f : A → R), sm K (fun z => K.mul (w z) (f (a h t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ h t (f : A → R), sm K (fun z => K.mul (w z) (f (b h t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (st : ∀ h t x y, O.le (K.mul (c h t) (K.mul (V x y) (V x y))) (K.mul (V (a h t x) (a h (t + 1) y)) (V (b h t x) (b h (t + 1) y))))
    (ea : ∀ h y, a h (0 + n + 1) y = y) (eb : ∀ h y, b h (0 + n + 1) y = y) (C : R) (C0 : O.le K.zero C) (hC : ∀ h, O.le C (pc K (c h) 0 n)) :
    O.le (K.mul (K.mul C (sm K v H)) (K.mul (tr K w (pow K w V l n) l) (tr K w (pow K w V l n) l))) (hs K w (pow K w V l n) l) :=
  ball K O w l (pow K w V l n) sn H v (fun h => a h 0) (fun h => b h 0) rt h1 w0 W (pow_nn K O w V l w0 V0 n) v0 bp bm half C C0 (fun h x => by
    have s := shift0 K O w V l rt w0 V0 (a h) (b h) (c h) (c0 h) (ia h) (ib h) (st h) n (ea h) (eb h) x
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (hC h)) (TwistGap.sq0 K O (pow K w V l n x x))) ?_) s
    lib_ring)

end

end BallLoss

#print axioms BallLoss.wcs
#print axioms BallLoss.ball
#print axioms BallLoss.ball_pow
