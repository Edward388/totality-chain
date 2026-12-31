/-
  ym/TwPot — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 39): the cost of a changing mass by a potential
  which changes with the site.
  The chain is that of ym/TwNet: rates G_n = 1 + g_n, h_n G_n = 1, corrections x_{n+1} = h_n² x_n + D_n, D_n = (h_{n+1} − h_n) − 3 δ_n, w = h / (1 − h²).
  The potential is w_n x + q_n x².  In ym/TwNet.net the weight of the square is one constant; here it follows the mass.
    one      for 4 a b = 1 and a ≤ q − q' h⁴: h x + (w' x' + q' x'²) ≤ (w x + q x²) + w' D + q' D² + b (h² ((w' − w) + 2 q' D))²
    dw       **w' − w = (h' − h)(1 + h h') v v'**, v = 1 / (1 − h²)
    aa       q' ≤ (1 + g) q gives 3 g h³ q ≤ q − q' h⁴
    step     with q = 1/(4 g²): the last term is (g G³/3) (h² ((h' − h)(1 + h h') v v' + D/(2 g'²)))²
    run      **the sum: Σ h_i x_i + (w_n x_n + q_n x_n²) ≤ (w_0 x_0 + q_0 x_0²) + Σ (w_{i+1} D_i + q_{i+1} D_i² + the last terms)**
  The only condition on the change of the mass is 1/g_{n+1}² ≤ (1 + g_n)/g_n².  By hand, for small g, the last term is (Δg)²/(3 g³) and w D contains the gain
  −3 δ/(2 g); these leading terms are not extracted here.  Over every ordered commutative ring; the inverses are hypotheses.
  Lean 4 core only, no axioms.
-/
import ym.TwGrow

namespace TwPot

open YMChain QBinom UVRec GaussLoss GaussSum
open TwLog (Hr)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **one step** -/
theorem one (h w w' q q' D x a b : R) (hw : K.mul w (K.add K.one (K.neg (K.mul h h))) = h) (a0 : O.le K.zero a) (ab : K.mul (fo K) (K.mul a b) = K.one)
    (ha : O.le a (K.add q (K.neg (K.mul q' (K.mul (K.mul h h) (K.mul h h)))))) :
    O.le (K.add (K.mul h x) (K.add (K.mul w' (K.add (K.mul (K.mul h h) x) D)) (K.mul q' (K.mul (K.add (K.mul (K.mul h h) x) D) (K.add (K.mul (K.mul h h) x) D)))))
      (K.add (K.add (K.mul w x) (K.mul q (K.mul x x))) (K.add (K.add (K.mul w' D) (K.mul q' (K.mul D D)))
        (K.mul b (K.mul (K.mul (K.mul h h) (K.add (K.add w' (K.neg w)) (K.mul (tw K) (K.mul q' D)))) (K.mul (K.mul h h) (K.add (K.add w' (K.neg w)) (K.mul (tw K) (K.mul q' D)))))))) := by
  have m1 := O.mul_nonneg _ _ (TwistGap.sq0 K O x) (to_sub K O _ _ ha)
  have m2 := O.mul_nonneg _ _ a0 (TwistGap.sq0 K O (K.add x (K.neg (K.mul (K.mul (tw K) b) (K.mul (K.mul h h) (K.add (K.add w' (K.neg w)) (K.mul (tw K) (K.mul q' D))))))))
  refine of_cert K O _ _ _ (nn_add K O _ _ m1 m2) ?_
  have e : K.mul h x = K.mul (K.mul w (K.add K.one (K.neg (K.mul h h)))) x := by rw [hw]
  rw [e]
  have s : ∀ S : R, K.mul a (K.mul (K.add x (K.neg (K.mul (K.mul (tw K) b) S))) (K.add x (K.neg (K.mul (K.mul (tw K) b) S)))) =
      K.add (K.mul a (K.mul x x)) (K.add (K.neg (K.mul (K.mul (fo K) (K.mul a b)) (K.mul S x))) (K.mul (K.mul (fo K) (K.mul a b)) (K.mul b (K.mul S S)))) := fun S => by
    unfold fo tw
    lib_ring
  rw [s, ab]
  generalize K.mul h h = z
  unfold tw
  lib_ring

/-- **the change of w** -/
theorem dw (h h' w w' v v' : R) (hw : w = K.mul h v) (hw' : w' = K.mul h' v') (hv : K.mul v (K.add K.one (K.neg (K.mul h h))) = K.one)
    (hv' : K.mul v' (K.add K.one (K.neg (K.mul h' h'))) = K.one) :
    K.add w' (K.neg w) = K.mul (K.mul (K.add h' (K.neg h)) (K.add K.one (K.mul h h'))) (K.mul v v') := by
  have e : K.mul (K.mul (K.add h' (K.neg h)) (K.add K.one (K.mul h h'))) (K.mul v v') =
      K.add (K.mul (K.mul h' v') (K.mul v (K.add K.one (K.neg (K.mul h h))))) (K.neg (K.mul (K.mul h v) (K.mul v' (K.add K.one (K.neg (K.mul h' h')))))) := by lib_ring
  rw [e, hv, hv', hw, hw']
  lib_ring

/-- **the room for the square** -/
theorem aa (h1 : O.le K.zero K.one) (g h q q' : R) (g0 : O.le K.zero g) (h0 : O.le K.zero h) (q0 : O.le K.zero q) (gh : K.mul h (K.add K.one g) = K.one)
    (hq : O.le q' (K.mul (K.add K.one g) q)) :
    O.le (K.mul q (K.mul (K.mul (K.add K.one (tw K)) g) (K.mul h (K.mul h h)))) (K.add q (K.neg (K.mul q' (K.mul (K.mul h h) (K.mul h h))))) := by
  have hh := O.mul_nonneg _ _ h0 h0
  have t3 : O.le K.zero (K.add K.one (tw K)) := nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)
  have m1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hh hh) (to_sub K O _ _ hq)
  have m2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ q0 (O.mul_nonneg _ _ h0 hh)) (nn_add K O _ _ (O.mul_nonneg _ _ t3 (O.mul_nonneg _ _ g0 g0)) (O.mul_nonneg _ _ g0 (O.mul_nonneg _ _ g0 g0)))
  refine of_cert K O _ _ _ (nn_add K O _ _ m1 m2) ?_
  have e : q = K.mul q (K.mul (K.mul h (K.add K.one g)) (K.mul (K.mul h (K.add K.one g)) (K.mul h (K.add K.one g)))) := by
    rw [gh]
    lib_ring
  have f : K.mul (K.mul (K.mul h h) (K.mul h h)) (K.add (K.mul (K.add K.one g) q) (K.neg q')) =
      K.add (K.mul (K.mul h (K.add K.one g)) (K.mul q (K.mul h (K.mul h h)))) (K.neg (K.mul q' (K.mul (K.mul h h) (K.mul h h)))) := by lib_ring
  rw [f, gh]
  have g' : K.add (K.add q (K.neg (K.mul q' (K.mul (K.mul h h) (K.mul h h))))) (K.neg (K.mul q (K.mul (K.mul (K.add K.one (tw K)) g) (K.mul h (K.mul h h))))) =
      K.add (K.add (K.mul q (K.mul (K.mul h (K.add K.one g)) (K.mul (K.mul h (K.add K.one g)) (K.mul h (K.add K.one g))))) (K.neg (K.mul q' (K.mul (K.mul h h) (K.mul h h)))))
        (K.neg (K.mul q (K.mul (K.mul (K.add K.one (tw K)) g) (K.mul h (K.mul h h))))) := by rw [← e]
  rw [g']
  unfold tw
  lib_ring

/-! ## along the chain -/

variable (g h u v w x D : Nat → R) (t s : R)

/-- 1/(4 g²) -/
def qq (n : Nat) : R := K.mul s (K.mul (u n) (u n))
/-- the change of w and of the square -/
def Sg (n : Nat) : R := K.mul (K.mul (h n) (h n)) (K.add (K.mul (K.mul (K.add (h (n + 1)) (K.neg (h n))) (K.add K.one (K.mul (h n) (h (n + 1))))) (K.mul (v n) (v (n + 1)))) (K.mul (tw K) (K.mul (qq K u s (n + 1)) (D n))))
/-- g G³ / 3 -/
def bb (n : Nat) : R := K.mul (K.mul t (g n)) (K.mul (K.add K.one (g n)) (K.mul (K.add K.one (g n)) (K.add K.one (g n))))
/-- the terms of one site -/
def tm (n : Nat) : R := K.add (K.add (K.mul (w (n + 1)) (D n)) (K.mul (qq K u s (n + 1)) (K.mul (D n) (D n)))) (K.mul (bb K g t n) (K.mul (Sg K h u v D s n) (Sg K h u v D s n)))
/-- the potential -/
def Ph (n : Nat) : R := K.add (K.mul (w n) (x n)) (K.mul (qq K u s n) (K.mul (x n) (x n)))

variable (h1 : O.le K.zero K.one) (ht : K.mul (K.add K.one (tw K)) t = K.one) (hs : K.mul (fo K) s = K.one) (s0 : O.le K.zero s)
  (g0 : ∀ n, O.le K.zero (g n)) (h0 : ∀ n, O.le K.zero (h n)) (gh : ∀ n, K.mul (h n) (K.add K.one (g n)) = K.one) (hu : ∀ n, K.mul (u n) (g n) = K.one)
  (hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one) (hw : ∀ n, w n = K.mul (h n) (v n))
  (slow : ∀ n, O.le (K.mul (u (n + 1)) (u (n + 1))) (K.mul (K.add K.one (g n)) (K.mul (u n) (u n))))
  (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (D n))

include h1 ht hs s0 g0 h0 gh hu hv hw slow hx in
/-- **one step along the chain** -/
theorem step (n : Nat) : O.le (K.add (K.mul (h n) (x n)) (Ph K u w x s (n + 1))) (K.add (Ph K u w x s n) (tm K g h u v w D t s n)) := by
  have h3 := O.mul_nonneg _ _ (h0 n) (O.mul_nonneg _ _ (h0 n) (h0 n))
  have t3 : O.le K.zero (K.add K.one (tw K)) := nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)
  have q0 : O.le K.zero (qq K u s n) := O.mul_nonneg _ _ s0 (TwistGap.sq0 K O (u n))
  have sl : O.le (qq K u s (n + 1)) (K.mul (K.add K.one (g n)) (qq K u s n)) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ s0 (to_sub K O _ _ (slow n))) ?_
    unfold qq
    generalize K.mul (u (n + 1)) (u (n + 1)) = a
    generalize K.mul (u n) (u n) = b
    lib_ring
  have a := aa K O h1 (g n) (h n) (qq K u s n) (qq K u s (n + 1)) (g0 n) (h0 n) q0 (gh n) sl
  have ab : K.mul (fo K) (K.mul (K.mul (qq K u s n) (K.mul (K.mul (K.add K.one (tw K)) (g n)) (K.mul (h n) (K.mul (h n) (h n))))) (bb K g t n)) = K.one := by
    have e : K.mul (fo K) (K.mul (K.mul (qq K u s n) (K.mul (K.mul (K.add K.one (tw K)) (g n)) (K.mul (h n) (K.mul (h n) (h n))))) (bb K g t n)) =
        K.mul (K.mul (K.mul (fo K) s) (K.mul (K.add K.one (tw K)) t)) (K.mul (K.mul (K.mul (u n) (g n)) (K.mul (u n) (g n)))
          (K.mul (K.mul (h n) (K.add K.one (g n))) (K.mul (K.mul (h n) (K.add K.one (g n))) (K.mul (h n) (K.add K.one (g n)))))) := by
      unfold qq bb
      generalize K.add K.one (g n) = G
      generalize K.add K.one (tw K) = c
      generalize fo K = f
      lib_ring
    rw [e, hs, ht, hu, gh]
    lib_ring
  have hw1 : K.mul (w n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = h n := by
    have e : K.mul (K.mul (h n) (v n)) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.mul (h n) (K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n))))) := by lib_ring
    rw [hw, e, hv]
    lib_ring
  have p := one K O (h n) (w n) (w (n + 1)) (qq K u s n) (qq K u s (n + 1)) (D n) (x n) _ (bb K g t n) hw1
    (O.mul_nonneg _ _ q0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ t3 (g0 n)) h3)) ab a
  rw [dw K (h n) (h (n + 1)) (w n) (w (n + 1)) (v n) (v (n + 1)) (hw n) (hw (n + 1)) (hv n) (hv (n + 1)), ← hx n] at p
  exact p

include h1 ht hs s0 g0 h0 gh hu hv hw slow hx in
/-- **the sum along the chain** -/
theorem run : ∀ n, O.le (K.add (Hr K (fun i => K.mul (h i) (x i)) n) (Ph K u w x s n)) (K.add (Ph K u w x s 0) (Hr K (tm K g h u v w D t s) n))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.add K.zero (Ph K u w x s 0) = K.add (Ph K u w x s 0) K.zero
      generalize Ph K u w x s 0 = a
      lib_ring)
  | n + 1 => by
    have a := run n
    have b := step K O g h u v w x D t s h1 ht hs s0 g0 h0 gh hu hv hw slow hx n
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ b)) ?_
    show K.add (K.add (Ph K u w x s 0) (K.add (Hr K (tm K g h u v w D t s) n) (tm K g h u v w D t s n)))
      (K.neg (K.add (K.add (Hr K (fun i => K.mul (h i) (x i)) n) (K.mul (h n) (x n))) (Ph K u w x s (n + 1)))) = _
    generalize Hr K (fun i => K.mul (h i) (x i)) n = a1
    generalize Hr K (tm K g h u v w D t s) n = a2
    generalize tm K g h u v w D t s n = a3
    generalize Ph K u w x s (n + 1) = a4
    generalize Ph K u w x s n = a5
    generalize Ph K u w x s 0 = a6
    generalize K.mul (h n) (x n) = a7
    lib_ring

end TwPot
#print axioms TwPot.one
#print axioms TwPot.dw
#print axioms TwPot.aa
#print axioms TwPot.step
#print axioms TwPot.run
