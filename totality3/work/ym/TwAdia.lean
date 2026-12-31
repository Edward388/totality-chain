/-
  ym/TwAdia — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 31): an open chain whose mass changes from site to
  site, compared with the product of the local rates of growth.
  p_n = G_n + h_n with G_n h_n = 1 is the diagonal, C the determinant of ym/TwPiv with full links, and
  x_{n+1} = h_n² x_n + (h_{n+1} − h_n) a moving correction; no smallness of the changes and no smoothness in n is assumed.
    stp      **C_{n+1} ≤ (G_n + x_n) C_n**, as long as G_n + x_n ≥ 1; the condition holds with the margin h_n² x_n²
    prd      C_n ≤ Π_{i<n} (G_i + x_i)
    abel     **Σ_{i<n} h_i x_i + w_n x_n = w_0 x_0 + Σ_{i<n} (w_i (h_{i+1} − h_i) + x_{i+1} (w_{i+1} − w_i))**, w = h / (1 − h²)
    ener     **Σ_{i<n} (1 − h_i²) x_i² + x_n² ≤ x_0² + Σ_{i<n} v_i (h_{i+1} − h_i)²**, v = 1 / (1 − h²)
    cst      2 Σ x_{i+1} (w_{i+1} − w_i) ≤ Σ (r_i x_{i+1}² + s_i (w_{i+1} − w_i)²) for r_i s_i = 1
  So the logarithm of the determinant exceeds the sum of the local ones by Σ h_i x_i at most.  Of this the sum of w_i (h_{i+1} − h_i) is of first order
  and depends on the two ends up to its Riemann error (not proved here), and the rest is of second order in the changes: for a mass σ² the size is
  (Δσ)²/σ³.  The constant of this cost against the gain of ym/TwGain is not computed here.
  Over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwGain
import ym.TwLog

namespace TwAdia

open YMChain QBinom UVRec GaussLoss GaussSum
open TwPiv (C C_s)
open TwGroup (mul2)
open TwistDet (can)
open TwLog (Hr)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (p G h x : Nat → R)

/-- h_{n+1} − h_n -/
def dh (h : Nat → R) (n : Nat) : R := K.add (h (n + 1)) (K.neg (h n))

variable (gh : ∀ n, K.mul (G n) (h n) = K.one) (hp : ∀ n, p n = K.add (G n) (h n)) (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (dh K h n))
  (r1 : ∀ n, O.le K.one (K.add (G n) (x n)))

include gh hp hx r1 in
/-- **a moving barrier** -/
theorem stp (C0 : ∀ n, O.le K.zero (C K p (fun _ => K.one) n)) (h0 : O.le (p 0) (K.add (G 0) (x 0))) :
    ∀ n, O.le (C K p (fun _ => K.one) (n + 1)) (K.mul (K.add (G n) (x n)) (C K p (fun _ => K.one) n))
  | 0 => by
    show O.le (p 0) (K.mul (K.add (G 0) (x 0)) K.one)
    refine O.le_trans _ _ _ h0 (R2aAbs.leq K O _ _ ?_)
    generalize K.add (G 0) (x 0) = y
    lib_ring
  | n + 1 => by
    have q := stp C0 h0 n
    refine can K O (K.add (G n) (x n)) _ _ (r1 n) ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ q) (O.mul_nonneg _ _ (TwistGap.sq0 K O (K.mul (h n) (x n))) (C0 (n + 1)))) ?_
    rw [C_s, hp, hx]
    have g := gh n
    revert g
    unfold dh
    generalize C K p (fun _ => K.one) (n + 1) = c'
    generalize C K p (fun _ => K.one) n = c
    generalize G (n + 1) = a'
    generalize h (n + 1) = z'
    generalize G n = a
    generalize h n = z
    generalize x n = y
    intro g
    have e : K.add (K.mul (K.add a y) (K.mul (K.add a' (K.add (K.mul (K.mul z z) y) (K.add z' (K.neg z)))) c'))
          (K.neg (K.mul (K.add a y) (K.add (K.mul (K.add a' z') c') (K.neg (K.mul K.one c))))) =
        K.add (K.mul (K.add a y) c) (K.add (K.mul (K.mul (K.mul a z) (K.mul z y)) c') (K.add (K.neg (K.mul (K.mul a z) c')) (K.add (K.mul (K.mul (K.mul z y) (K.mul z y)) c') (K.neg (K.mul (K.mul z y) c'))))) := by lib_ring
    rw [e, g]
    lib_ring

/-- the product of the rates -/
def Pr : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (K.add (G n) (x n)) (Pr n)

include gh hp hx r1 in
theorem prd (h1 : O.le K.zero K.one) (C0 : ∀ n, O.le K.zero (C K p (fun _ => K.one) n)) (h0 : O.le (p 0) (K.add (G 0) (x 0))) :
    ∀ n, O.le (C K p (fun _ => K.one) n) (Pr K G x n)
  | 0 => O.le_refl _
  | n + 1 => O.le_trans _ _ _ (stp K O p G h x gh hp hx r1 C0 h0 n)
      (mul2 K O _ _ _ _ (O.le_trans _ _ _ h1 (r1 n)) (C0 n) (O.le_refl _) (prd h1 C0 h0 n))

variable (w v : Nat → R) (hw : ∀ n, K.mul (w n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = h n) (hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one)

include hx hw in
/-- **summation by parts** -/
theorem abel : ∀ n, K.add (Hr K (fun i => K.mul (h i) (x i)) n) (K.mul (w n) (x n)) =
    K.add (K.mul (w 0) (x 0)) (Hr K (fun i => K.add (K.mul (w i) (dh K h i)) (K.mul (x (i + 1)) (dh K w i))) n)
  | 0 => by
    show K.add K.zero (K.mul (w 0) (x 0)) = K.add (K.mul (w 0) (x 0)) K.zero
    generalize K.mul (w 0) (x 0) = y
    lib_ring
  | n + 1 => by
    have q := abel n
    have a : K.add (K.mul (h n) (x n)) (K.mul (w (n + 1)) (x (n + 1))) = K.add (K.mul (w n) (x n)) (K.add (K.mul (w n) (dh K h n)) (K.mul (x (n + 1)) (dh K w n))) := by
      have e := hw n
      have k := hx n
      have t : K.mul (h n) (x n) = K.mul (w n) (K.add (x n) (K.add (K.neg (x (n + 1))) (dh K h n))) := by
        rw [k]
        revert e
        generalize h n = z
        generalize w n = u
        generalize x n = y
        generalize dh K h n = d
        intro e
        have f : K.mul u (K.add y (K.add (K.neg (K.add (K.mul (K.mul z z) y) d)) d)) = K.mul (K.mul u (K.add K.one (K.neg (K.mul z z)))) y := by lib_ring
        rw [f, e]
      rw [t]
      generalize x (n + 1) = y'
      generalize dh K h n = d
      unfold dh
      generalize w (n + 1) = u'
      generalize w n = u
      generalize x n = y
      lib_ring
    show K.add (K.add (Hr K (fun i => K.mul (h i) (x i)) n) (K.mul (h n) (x n))) (K.mul (w (n + 1)) (x (n + 1))) =
      K.add (K.mul (w 0) (x 0)) (K.add (Hr K (fun i => K.add (K.mul (w i) (dh K h i)) (K.mul (x (i + 1)) (dh K w i))) n) (K.add (K.mul (w n) (dh K h n)) (K.mul (x (n + 1)) (dh K w n))))
    revert a q
    generalize Hr K (fun i => K.mul (h i) (x i)) n = s
    generalize Hr K (fun i => K.add (K.mul (w i) (dh K h i)) (K.mul (x (i + 1)) (dh K w i))) n = t
    generalize K.add (K.mul (w n) (dh K h n)) (K.mul (x (n + 1)) (dh K w n)) = u
    generalize K.mul (h n) (x n) = a1
    generalize K.mul (w (n + 1)) (x (n + 1)) = a2
    generalize K.mul (w n) (x n) = a3
    generalize K.mul (w 0) (x 0) = a4
    intro q a
    have e1 : K.add (K.add s a1) a2 = K.add s (K.add a1 a2) := by lib_ring
    have e2 : K.add s (K.add a3 u) = K.add (K.add s a3) u := by lib_ring
    rw [e1, a, e2, q]
    lib_ring

include hx hv in
/-- one site of the energy -/
theorem en1 (v0 : ∀ n, O.le K.zero (v n)) (n : Nat) : O.le (K.add (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.mul (x n) (x n))) (K.mul (x (n + 1)) (x (n + 1))))
    (K.add (K.mul (x n) (x n)) (K.mul (v n) (K.mul (dh K h n) (dh K h n)))) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (h n)) (v0 n))
    (TwistGap.sq0 K O (K.add (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (x n)) (K.neg (dh K h n))))) ?_
  rw [hx]
  have e := hv n
  revert e
  generalize dh K h n = d
  generalize x n = y
  generalize h n = z
  generalize v n = u
  intro e
  have f : K.mul (K.mul (K.mul z z) u) (K.mul (K.add (K.mul (K.add K.one (K.neg (K.mul z z))) y) (K.neg d)) (K.add (K.mul (K.add K.one (K.neg (K.mul z z))) y) (K.neg d))) =
      K.add (K.add (K.mul (K.mul u (K.add K.one (K.neg (K.mul z z)))) (K.mul (K.mul z z) (K.add (K.mul (K.add K.one (K.neg (K.mul z z))) (K.mul y y)) (K.neg (K.add (K.mul y d) (K.mul y d))))))
        (K.mul u (K.mul d d))) (K.neg (K.mul (K.mul u (K.add K.one (K.neg (K.mul z z)))) (K.mul d d))) := by lib_ring
  rw [f, e]
  lib_ring

include hx hv in
/-- **the correction is bounded by the changes** -/
theorem ener (v0 : ∀ n, O.le K.zero (v n)) : ∀ n, O.le (K.add (Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (K.mul (x i) (x i))) n) (K.mul (x n) (x n)))
    (K.add (K.mul (x 0) (x 0)) (Hr K (fun i => K.mul (v i) (K.mul (dh K h i) (dh K h i))) n))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.add K.zero (K.mul (x 0) (x 0)) = K.add (K.mul (x 0) (x 0)) K.zero
      generalize K.mul (x 0) (x 0) = y
      lib_ring)
  | n + 1 => by
    have a := en1 K O h x hx v hv v0 n
    have b := ener v0 n
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ b)) ?_
    show K.add (K.add (K.mul (x 0) (x 0)) (K.add (Hr K _ n) (K.mul (v n) (K.mul (dh K h n) (dh K h n)))))
      (K.neg (K.add (K.add (Hr K _ n) (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.mul (x n) (x n)))) (K.mul (x (n + 1)) (x (n + 1))))) = _
    generalize Hr K (fun i => K.mul (v i) (K.mul (dh K h i) (dh K h i))) n = s
    generalize Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (K.mul (x i) (x i))) n = t
    generalize K.mul (v n) (K.mul (dh K h n) (dh K h n)) = a1
    generalize K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.mul (x n) (x n)) = a2
    generalize K.mul (x (n + 1)) (x (n + 1)) = a3
    generalize K.mul (x n) (x n) = a4
    generalize K.mul (x 0) (x 0) = a5
    lib_ring

/-- **the cost of second order** -/
theorem cst (r s : Nat → R) (hr : ∀ i, K.mul (r i) (s i) = K.one) (r0 : ∀ i, O.le K.zero (r i)) (y z : Nat → R) :
    ∀ n, O.le (Hr K (fun i => K.add (K.mul (y i) (z i)) (K.mul (y i) (z i))) n) (Hr K (fun i => K.add (K.mul (r i) (K.mul (y i) (y i))) (K.mul (s i) (K.mul (z i) (z i)))) n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (cst r s hr r0 y z n) (by
      show O.le (K.add (K.mul (y n) (z n)) (K.mul (y n) (z n))) (K.add (K.mul (r n) (K.mul (y n) (y n))) (K.mul (s n) (K.mul (z n) (z n))))
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (r0 n) (TwistGap.sq0 K O (K.add (y n) (K.neg (K.mul (s n) (z n)))))) ?_
      have e := hr n
      revert e
      generalize r n = a
      generalize s n = b
      generalize y n = c
      generalize z n = d
      intro e
      have f : K.mul a (K.mul (K.add c (K.neg (K.mul b d))) (K.add c (K.neg (K.mul b d)))) =
          K.add (K.add (K.mul a (K.mul c c)) (K.mul (K.mul a b) (K.mul b (K.mul d d)))) (K.neg (K.mul (K.mul a b) (K.add (K.mul c d) (K.mul c d)))) := by lib_ring
      rw [f, e]
      lib_ring)

end TwAdia
#print axioms TwAdia.stp
#print axioms TwAdia.prd
#print axioms TwAdia.abel
#print axioms TwAdia.en1
#print axioms TwAdia.ener
#print axioms TwAdia.cst
