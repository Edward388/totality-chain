/-
  ym/TwDist — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 81): the triangular map of ym/TwTria is near the
  identity, uniformly in the length of the chain.
  0 ≤ c'_t ≤ κ, w = 1 − κ, i w = 1.
    cvx      (c d + e)² ≤ κ d² + i e² for 0 ≤ c ≤ κ
    rec      d_{t+1} = c'_t d_t + e_t gives w Σ_{t<n} d_t² + d_n² ≤ d_0² + i Σ_{t<n} e_t²
    dist     **w Σ_{t<n} (f'_t − f_t)² + (f'_n − f_n)² ≤ (s_0 − 1)² f_0² + 2 i (A Σ_{t<n} f_t² + B Σ_{t<n} g_t²)** when (c'_t − c_t)² ≤ A and
             (s_{t+1} − 1)² ≤ B, where g_t = f_{t+1} − c_t f_t
  The two sums on the right are parts of the quadratic form (ym/TwTria.sqs), so the map moves f by a small part of its own size when the pivots of the two
  backgrounds are near each other.  The sizes of A, B and κ for the background of the box are not computed here; for a mode with the mass m one has w of
  the size of m^{1/2}.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwTria

namespace TwDist

open YMChain QBinom UVRec GaussLoss
open TwLog (Hr)
open TwTria (gd mp dev)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cvx (c d e κ i : R) (hi : K.mul i (K.add K.one (K.neg κ)) = K.one) (i0 : O.le K.zero i) (c0 : O.le K.zero c) (hc : O.le c κ) :
    O.le (K.mul (K.add (K.mul c d) e) (K.add (K.mul c d) e)) (K.add (K.mul κ (K.mul d d)) (K.mul i (K.mul e e))) := by
  have k0 := to_sub K O _ _ hc
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 (nn_add K O _ _ (nn_add K O _ _ k0 c0) c0)) (TwistGap.sq0 K O d)
  have b := O.mul_nonneg _ _ i0 (nn_add K O _ _ (O.mul_nonneg _ _ k0 (nn_add K O _ _ (TwistGap.sq0 K O (K.mul (K.add K.one (K.neg κ)) d)) (TwistGap.sq0 K O e)))
    (O.mul_nonneg _ _ c0 (TwistGap.sq0 K O (K.add (K.mul (K.add K.one (K.neg κ)) d) (K.neg e)))))
  refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
  have h : K.mul i (K.add (K.mul (K.add κ (K.neg c)) (K.add (K.mul (K.mul (K.add K.one (K.neg κ)) d) (K.mul (K.add K.one (K.neg κ)) d)) (K.mul e e)))
      (K.mul c (K.mul (K.add (K.mul (K.add K.one (K.neg κ)) d) (K.neg e)) (K.add (K.mul (K.add K.one (K.neg κ)) d) (K.neg e))))) =
      K.add (K.add (K.mul (K.mul i (K.add K.one (K.neg κ))) (K.add (K.mul (K.mul κ (K.add K.one (K.neg κ))) (K.mul d d)) (K.neg (K.mul (K.add c c) (K.mul d e)))))
        (K.mul i (K.mul e e))) (K.neg (K.mul (K.mul i (K.add K.one (K.neg κ))) (K.mul e e))) := by lib_ring
  rw [h, hi]
  lib_ring

/-- **the recursion** -/
theorem rec (c d e : Nat → R) (κ i : R) (hi : K.mul i (K.add K.one (K.neg κ)) = K.one) (i0 : O.le K.zero i) (c0 : ∀ t, O.le K.zero (c t)) (hc : ∀ t, O.le (c t) κ)
    (hd : ∀ t, d (t + 1) = K.add (K.mul (c t) (d t)) (e t)) : ∀ n,
    O.le (K.add (K.mul (K.add K.one (K.neg κ)) (Hr K (fun t => K.mul (d t) (d t)) n)) (K.mul (d n) (d n))) (K.add (K.mul (d 0) (d 0)) (K.mul i (Hr K (fun t => K.mul (e t) (e t)) n)))
  | 0 => by
    refine R2aAbs.leq K O _ _ ?_
    show K.add (K.mul (K.add K.one (K.neg κ)) K.zero) (K.mul (d 0) (d 0)) = K.add (K.mul (d 0) (d 0)) (K.mul i K.zero)
    lib_ring
  | n + 1 => by
    have a := rec c d e κ i hi i0 c0 hc hd n
    have b := cvx K O (c n) (d n) (e n) κ i hi i0 (c0 n) (hc n)
    rw [← hd n] at b
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ b)) ?_
    show K.add (K.add (K.mul (d 0) (d 0)) (K.mul i (K.add (Hr K (fun t => K.mul (e t) (e t)) n) (K.mul (e n) (e n)))))
      (K.neg (K.add (K.mul (K.add K.one (K.neg κ)) (K.add (Hr K (fun t => K.mul (d t) (d t)) n) (K.mul (d n) (d n)))) (K.mul (d (n + 1)) (d (n + 1))))) = _
    generalize Hr K (fun t => K.mul (e t) (e t)) n = x
    generalize Hr K (fun t => K.mul (d t) (d t)) n = y
    lib_ring

theorem src (u v x y A B : R) (hA : O.le (K.mul u u) A) (hB : O.le (K.mul v v) B) :
    O.le (K.mul (K.add (K.mul u x) (K.mul v y)) (K.add (K.mul u x) (K.mul v y))) (K.mul (tw K) (K.add (K.mul A (K.mul x x)) (K.mul B (K.mul y y)))) := by
  have a := O.mul_nonneg _ _ (to_sub K O _ _ hA) (TwistGap.sq0 K O x)
  have b := O.mul_nonneg _ _ (to_sub K O _ _ hB) (TwistGap.sq0 K O y)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ a a) (nn_add K O _ _ b b)) (TwistGap.sq0 K O (K.add (K.mul u x) (K.neg (K.mul v y))))) ?_
  unfold tw
  lib_ring

/-- the sum of the sources -/
theorem ssr (u v x y : Nat → R) (A B : R) (hA : ∀ t, O.le (K.mul (u t) (u t)) A) (hB : ∀ t, O.le (K.mul (v t) (v t)) B) : ∀ n,
    O.le (Hr K (fun t => K.mul (K.add (K.mul (u t) (x t)) (K.mul (v t) (y t))) (K.add (K.mul (u t) (x t)) (K.mul (v t) (y t)))) n)
      (K.mul (tw K) (K.add (K.mul A (Hr K (fun t => K.mul (x t) (x t)) n)) (K.mul B (Hr K (fun t => K.mul (y t) (y t)) n))))
  | 0 => by
    refine R2aAbs.leq K O _ _ ?_
    show K.zero = K.mul (tw K) (K.add (K.mul A K.zero) (K.mul B K.zero))
    generalize tw K = t
    lib_ring
  | n + 1 => by
    refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ (ssr u v x y A B hA hB n) (src K O (u n) (v n) (x n) (y n) A B (hA n) (hB n))) (R2aAbs.leq K O _ _ ?_)
    show _ = K.mul (tw K) (K.add (K.mul A (K.add (Hr K (fun t => K.mul (x t) (x t)) n) (K.mul (x n) (x n)))) (K.mul B (K.add (Hr K (fun t => K.mul (y t) (y t)) n) (K.mul (y n) (y n)))))
    generalize Hr K (fun t => K.mul (x t) (x t)) n = X
    generalize Hr K (fun t => K.mul (y t) (y t)) n = Y
    generalize tw K = t
    lib_ring

/-- **the distance of the map from the identity** -/
theorem dist (c c' s f : Nat → R) (κ i A B : R) (hi : K.mul i (K.add K.one (K.neg κ)) = K.one) (i0 : O.le K.zero i) (c0 : ∀ t, O.le K.zero (c' t)) (hc : ∀ t, O.le (c' t) κ)
    (hA : ∀ t, O.le (K.mul (K.add (c' t) (K.neg (c t))) (K.add (c' t) (K.neg (c t)))) A)
    (hB : ∀ t, O.le (K.mul (K.add (s (t + 1)) (K.neg K.one)) (K.add (s (t + 1)) (K.neg K.one))) B) (n : Nat) :
    O.le (K.add (K.mul (K.add K.one (K.neg κ)) (Hr K (fun t => K.mul (K.add (mp K c c' s f t) (K.neg (f t))) (K.add (mp K c c' s f t) (K.neg (f t)))) n))
        (K.mul (K.add (mp K c c' s f n) (K.neg (f n))) (K.add (mp K c c' s f n) (K.neg (f n)))))
      (K.add (K.mul (K.mul (K.add (s 0) (K.neg K.one)) (K.add (s 0) (K.neg K.one))) (K.mul (f 0) (f 0)))
        (K.mul i (K.mul (tw K) (K.add (K.mul A (Hr K (fun t => K.mul (f t) (f t)) n)) (K.mul B (Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n)))))) := by
  have a := rec K O c' (fun t => K.add (mp K c c' s f t) (K.neg (f t)))
    (fun t => K.add (K.mul (K.add (c' t) (K.neg (c t))) (f t)) (K.mul (K.add (s (t + 1)) (K.neg K.one)) (gd K c f t))) κ i hi i0 c0 hc (fun t => by
      refine (dev K c c' s f t).trans ?_
      exact K.add_assoc _ _ _) n
  have b := O.mul_nonneg _ _ i0 (to_sub K O _ _ (ssr K O (fun t => K.add (c' t) (K.neg (c t))) (fun t => K.add (s (t + 1)) (K.neg K.one)) f (gd K c f) A B hA hB n))
  have z : K.mul (K.add (mp K c c' s f 0) (K.neg (f 0))) (K.add (mp K c c' s f 0) (K.neg (f 0))) = K.mul (K.mul (K.add (s 0) (K.neg K.one)) (K.add (s 0) (K.neg K.one))) (K.mul (f 0) (f 0)) := by
    show K.mul (K.add (K.mul (s 0) (f 0)) (K.neg (f 0))) (K.add (K.mul (s 0) (f 0)) (K.neg (f 0))) = _
    lib_ring
  have a' : O.le _ (K.add (K.mul (K.add (mp K c c' s f 0) (K.neg (f 0))) (K.add (mp K c c' s f 0) (K.neg (f 0)))) _) := a
  rw [z] at a'
  refine O.le_trans _ _ _ a' (O.add_le_add _ _ _ _ (O.le_refl _) (of_cert K O _ _ _ b ?_))
  generalize Hr K (fun t => K.mul (f t) (f t)) n = x
  generalize Hr K (fun t => K.mul (gd K c f t) (gd K c f t)) n = y
  generalize tw K = t
  generalize Hr K _ n = q
  lib_ring

end TwDist
#print axioms TwDist.cvx
#print axioms TwDist.rec
#print axioms TwDist.src
#print axioms TwDist.ssr
#print axioms TwDist.dist
