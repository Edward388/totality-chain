/-
  ym/TwRel — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 82): the triangular map moves the field by a small part
  of the quadratic form, for low and high modes alike.
  Notations of ym/TwTria and ym/TwDist; w = 1 − κ, i w = 1, 0 ≤ w, all pivots r_t ≥ 1, 0 ≤ c_t ≤ κ, 0 ≤ c'_t ≤ κ; F the form of the background from which the map
  starts.
    parts    f_0² + Σ_{t<n} g_t² ≤ F
    own      **w² Σ_{t<n} f_t² ≤ F**
    rel      **w² Σ_{t<n} (f'_t − f_t)² ≤ (S + 2 (A i² + B)) F** when (s_0 − 1)² ≤ S, (c'_t − c_t)² ≤ A, (s_{t+1} − 1)² ≤ B
  So only the changes of the pivots relative to w count: A i² is the square of the relative change of c.  For a mode with the vector k on a box with the
  side L, w is of the size |k|/L and a background of the size z/L changes c by a multiple of z/L (estimate by hand), so A i² is of the size z²/|k|², for
  every L.  These sizes are HYPOTHESES here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwDist

namespace TwRel

open YMChain QBinom UVRec GaussLoss
open TwLog (Hr)
open TwTria (gd mp qf)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem hmo (f g : Nat → R) (h : ∀ t, O.le (f t) (g t)) : ∀ n, O.le (Hr K f n) (Hr K g n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (hmo f g h n) (h n)

theorem parts (p b r c f : Nat → R) (hc : ∀ t, K.mul (r (t + 1)) (c t) = b t) (hp : ∀ t, p t = K.add (r t) (K.mul (b t) (c t))) (r1 : ∀ t, O.le K.one (r t)) (n : Nat) :
    O.le (K.add (K.mul (f 0) (f 0)) (Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n)) (qf K p b r f n) := by
  rw [TwTria.sqs K p b r c f hc hp]
  have a : ∀ (u y : R), O.le K.one u → O.le (K.mul y y) (K.mul u (K.mul y y)) := fun u y hu =>
    of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hu) (TwistGap.sq0 K O y)) (by lib_ring)
  exact O.add_le_add _ _ _ _ (a _ _ (r1 0)) (hmo K O _ _ (fun t => a _ _ (r1 (t + 1))) n)

theorem fst (p b r c f : Nat → R) (hc : ∀ t, K.mul (r (t + 1)) (c t) = b t) (hp : ∀ t, p t = K.add (r t) (K.mul (b t) (c t))) (r1 : ∀ t, O.le K.one (r t)) (n : Nat) :
    O.le (K.mul (f 0) (f 0)) (qf K p b r f n) ∧ O.le (Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n) (qf K p b r f n) ∧ O.le K.zero (qf K p b r f n) := by
  have a := parts K O p b r c f hc hp r1 n
  have g0 : O.le K.zero (Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n) := TwKnot.hn K O _ (fun _ => TwistGap.sq0 K O _) n
  have f0 := TwistGap.sq0 K O (f 0)
  exact ⟨O.le_trans _ _ _ (of_cert K O _ _ _ g0 (by lib_ring)) a, O.le_trans _ _ _ (of_cert K O _ _ _ f0 (by lib_ring)) a, O.le_trans _ _ _ (nn_add K O _ _ f0 g0) a⟩

/-- **the field itself** -/
theorem own (p b r c f : Nat → R) (κ i : R) (hi : K.mul i (K.add K.one (K.neg κ)) = K.one) (i0 : O.le K.zero i) (k0 : O.le K.zero κ) (w0 : O.le K.zero (K.add K.one (K.neg κ)))
    (c0 : ∀ t, O.le K.zero (c t)) (ck : ∀ t, O.le (c t) κ)
    (hc : ∀ t, K.mul (r (t + 1)) (c t) = b t) (hp : ∀ t, p t = K.add (r t) (K.mul (b t) (c t))) (r1 : ∀ t, O.le K.one (r t)) (n : Nat) :
    O.le (K.mul (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) (Hr K (fun t => K.mul (f t) (f t)) n)) (qf K p b r f n) := by
  have a := TwDist.rec K O c f (gd K c f) κ i hi i0 c0 ck (fun t => by
    unfold gd
    lib_ring) n
  have q := parts K O p b r c f hc hp r1 n
  have x := O.mul_nonneg _ _ w0 (to_sub K O _ _ a)
  have y := O.mul_nonneg _ _ w0 (TwistGap.sq0 K O (f n))
  have z := O.mul_nonneg _ _ k0 (TwistGap.sq0 K O (f 0))
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ x y) z) ?_) q
  generalize Hr K (fun t => K.mul (f t) (f t)) n = X
  generalize Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n = Y
  have e : K.mul (K.add K.one (K.neg κ)) (K.add (K.add (K.mul (f 0) (f 0)) (K.mul i Y)) (K.neg (K.add (K.mul (K.add K.one (K.neg κ)) X) (K.mul (f n) (f n))))) =
      K.add (K.mul (K.add K.one (K.neg κ)) (K.add (K.mul (f 0) (f 0)) (K.neg (K.add (K.mul (K.add K.one (K.neg κ)) X) (K.mul (f n) (f n)))))) (K.mul (K.mul i (K.add K.one (K.neg κ))) Y) := by lib_ring
  rw [e, hi]
  lib_ring

/-- **the relative size of the move** -/
theorem rel (p b r c c' s f : Nat → R) (κ i A B S : R) (hi : K.mul i (K.add K.one (K.neg κ)) = K.one) (i0 : O.le K.zero i) (k0 : O.le K.zero κ)
    (w0 : O.le K.zero (K.add K.one (K.neg κ))) (c0 : ∀ t, O.le K.zero (c t)) (ck : ∀ t, O.le (c t) κ) (c0' : ∀ t, O.le K.zero (c' t)) (ck' : ∀ t, O.le (c' t) κ)
    (hc : ∀ t, K.mul (r (t + 1)) (c t) = b t) (hp : ∀ t, p t = K.add (r t) (K.mul (b t) (c t))) (r1 : ∀ t, O.le K.one (r t))
    (hA : ∀ t, O.le (K.mul (K.add (c' t) (K.neg (c t))) (K.add (c' t) (K.neg (c t)))) A) (A0 : O.le K.zero A)
    (hB : ∀ t, O.le (K.mul (K.add (s (t + 1)) (K.neg K.one)) (K.add (s (t + 1)) (K.neg K.one))) B) (B0 : O.le K.zero B)
    (hS : O.le (K.mul (K.add (s 0) (K.neg K.one)) (K.add (s 0) (K.neg K.one))) S) (S0 : O.le K.zero S) (n : Nat) :
    O.le (K.mul (K.mul (K.add K.one (K.neg κ)) (K.add K.one (K.neg κ))) (Hr K (fun t => K.mul (K.add (mp K c c' s f t) (K.neg (f t))) (K.add (mp K c c' s f t) (K.neg (f t)))) n))
      (K.mul (K.add S (K.mul (tw K) (K.add (K.mul A (K.mul i i)) B))) (qf K p b r f n)) := by
  have d := TwDist.dist K O c c' s f κ i A B hi i0 c0' ck' hA hB n
  have o := own K O p b r c f κ i hi i0 k0 w0 c0 ck hc hp r1 n
  have q := fst K O p b r c f hc hp r1 n
  have x := O.mul_nonneg _ _ w0 (to_sub K O _ _ d)
  have y := O.mul_nonneg _ _ w0 (TwistGap.sq0 K O (K.add (mp K c c' s f n) (K.neg (f n))))
  have z1 := O.mul_nonneg _ _ w0 (O.mul_nonneg _ _ (to_sub K O _ _ hS) (TwistGap.sq0 K O (f 0)))
  have z2 := O.mul_nonneg _ _ w0 (O.mul_nonneg _ _ S0 (to_sub K O _ _ q.1))
  have z3 := O.mul_nonneg _ _ k0 (O.mul_nonneg _ _ S0 q.2.2)
  have u := O.mul_nonneg _ _ (O.mul_nonneg _ _ A0 (O.mul_nonneg _ _ i0 i0)) (to_sub K O _ _ o)
  have v := O.mul_nonneg _ _ B0 (to_sub K O _ _ q.2.1)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ x y) (nn_add K O _ _ (nn_add K O _ _ z1 z2) z3)) (nn_add K O _ _ (nn_add K O _ _ u u) (nn_add K O _ _ v v))) ?_
  generalize Hr K (fun t => K.mul (K.add (mp K c c' s f t) (K.neg (f t))) (K.add (mp K c c' s f t) (K.neg (f t)))) n = D
  generalize K.add (mp K c c' s f n) (K.neg (f n)) = dn
  generalize K.mul (K.add (s 0) (K.neg K.one)) (K.add (s 0) (K.neg K.one)) = s1
  generalize qf K p b r f n = F
  generalize Hr K (fun t => K.mul (f t) (f t)) n = X
  generalize Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n = Y
  revert hi
  have hk : κ = K.add K.one (K.neg (K.add K.one (K.neg κ))) := by lib_ring
  generalize K.add K.one (K.neg κ) = w at hk ⊢
  rw [hk]
  intro hi
  have e1 : K.mul w (K.add (K.add (K.mul s1 (K.mul (f 0) (f 0))) (K.mul i (K.mul (tw K) (K.add (K.mul A X) (K.mul B Y))))) (K.neg (K.add (K.mul w D) (K.mul dn dn)))) =
      K.add (K.mul w (K.add (K.mul s1 (K.mul (f 0) (f 0))) (K.neg (K.add (K.mul w D) (K.mul dn dn))))) (K.mul (K.mul i w) (K.mul (tw K) (K.add (K.mul A X) (K.mul B Y)))) := by
    generalize tw K = t
    lib_ring
  have e2 : K.mul (K.mul A (K.mul i i)) (K.add F (K.neg (K.mul (K.mul w w) X))) = K.add (K.mul (K.mul A (K.mul i i)) F) (K.neg (K.mul A (K.mul (K.mul (K.mul i w) (K.mul i w)) X))) := by lib_ring
  rw [e1, e2, hi]
  unfold tw
  lib_ring

end TwRel
#print axioms TwRel.hmo
#print axioms TwRel.parts
#print axioms TwRel.fst
#print axioms TwRel.own
#print axioms TwRel.rel
