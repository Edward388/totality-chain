/-
  ym/TwNet — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 33): gain and cost in one chain.
  The diagonal is p_{n+1} ≤ G_{n+1} + h_{n+1} − 4 δ_n with G h = 1, the squares of the links are b_n ≥ 1 − δ_n, δ_n ≥ 0: the chain of the polarisation of
  ym/TwAnti for a background which moves in time, with its mass changing from site to site.  Put
  d_n = (h_{n+1} − h_n) − 3 δ_n and x_{n+1} = h_n² x_n + d_n.
    stp      **C_{n+1} ≤ (G_n + x_n) C_n**, as long as G_n + x_n ≥ 1
    abel     Σ_{i<n} h_i x_i + w_n x_n = w_0 x_0 + Σ_{i<n} (w_i d_i + x_{i+1} (w_{i+1} − w_i)), w = h / (1 − h²)
    ener     Σ_{i<n} (1 − h_i²) x_i² + x_n² ≤ x_0² + Σ_{i<n} v_i d_i², v = 1 / (1 − h²)
    net      **2 Σ_{i<n} h_i x_i + 2 w_n x_n + 6 Σ_{i<n} w_i δ_i ≤ 2 w_0 x_0 + 2 Σ_{i<n} w_i (h_{i+1} − h_i) + c (x_0² + Σ_{i≤n} v_i d_i²) + c' Σ_{i<n} v_{i+1} (w_{i+1} − w_i)²**
             for constants c c' = 1, c ≥ 0
  So the logarithm of the determinant is at most the sum of the local ones, a term of first order which belongs to the two ends, the cost of second order
  and minus the gain 3 Σ w δ.  For a small mass σ² one has w ≈ 1/(2σ), and the gain 3 δ/(2σ) and the cost (Δσ)²/(4σ³) for c = 1/(2σ²) are those of the
  count by hand; these approximations, the case of masses which vary by more than a constant factor, and the sum over the modes are not treated here.
  Over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwAng

namespace TwNet

open YMChain QBinom UVRec GaussLoss GaussSum
open TwPiv (C C_s)
open TwistDet (can)
open TwLog (Hr)
open TwAdia (dh cst)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (p b G h x δ d : Nat → R)

section
variable (gh : ∀ n, K.mul (G n) (h n) = K.one) (hp : ∀ n, O.le (p (n + 1)) (K.add (K.add (G (n + 1)) (h (n + 1))) (K.neg (K.mul (fo K) (δ n)))))
  (hb : ∀ n, O.le (K.add K.one (K.neg (δ n))) (b n)) (hb0 : ∀ n, O.le K.zero (b n)) (d0 : ∀ n, O.le K.zero (δ n))
  (hd : ∀ n, d n = K.add (dh K h n) (K.neg (K.mul (K.add K.one (tw K)) (δ n))))
  (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (d n)) (r1 : ∀ n, O.le K.one (K.add (G n) (x n)))

include gh hp hb hb0 d0 hd hx r1 in
/-- **the moving barrier with the gain** -/
theorem stp (h1 : O.le K.zero K.one) (C0 : ∀ n, O.le K.zero (C K p b n)) (h0 : O.le (p 0) (K.add (G 0) (x 0))) : ∀ n, O.le (C K p b (n + 1)) (K.mul (K.add (G n) (x n)) (C K p b n))
  | 0 => by
    show O.le (p 0) (K.mul (K.add (G 0) (x 0)) K.one)
    refine O.le_trans _ _ _ h0 (R2aAbs.leq K O _ _ ?_)
    generalize K.add (G 0) (x 0) = y
    lib_ring
  | n + 1 => by
    have q := stp h1 C0 h0 n
    have ρ0 := O.le_trans _ _ _ h1 (r1 n)
    refine can K O (K.add (G n) (x n)) _ _ (r1 n) ?_
    have a1 := O.mul_nonneg _ _ (hb0 n) (to_sub K O _ _ q)
    have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ρ0 (to_sub K O _ _ (hp n))) (C0 (n + 1))
    have a3 := O.mul_nonneg _ _ (to_sub K O _ _ (hb n)) (C0 (n + 1))
    have a4 := O.mul_nonneg _ _ (TwistGap.sq0 K O (K.mul (h n) (x n))) (C0 (n + 1))
    have a5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (d0 n) (to_sub K O _ _ (r1 n))) (C0 (n + 1))
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a1 a2) (nn_add K O _ _ (nn_add K O _ _ a3 a4) a5)) ?_
    rw [C_s, hx, hd]
    have g := gh n
    revert g
    unfold dh
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize p (n + 1) = p'
    generalize b n = b'
    generalize δ n = e
    generalize G (n + 1) = a'
    generalize h (n + 1) = z'
    generalize G n = a
    generalize h n = z
    generalize x n = y
    intro g
    have g' : K.add (K.mul (K.mul a z) (K.add (K.mul z y) (K.neg K.one))) K.one = K.mul z y := by
      rw [g]
      lib_ring
    have e1 : K.add (K.mul (K.add a y) (K.mul (K.add a' (K.add (K.mul (K.mul z z) y) (K.add (K.add z' (K.neg z)) (K.neg (K.mul (K.add K.one (tw K)) e))))) c'))
          (K.neg (K.mul (K.add a y) (K.add (K.mul p' c') (K.neg (K.mul b' c))))) =
        K.add (K.add (K.add (K.mul b' (K.add (K.mul (K.add a y) c) (K.neg c'))) (K.mul (K.mul (K.add a y) (K.add (K.add (K.add a' z') (K.neg (K.mul (fo K) e))) (K.neg p'))) c'))
          (K.add (K.add (K.mul (K.add b' (K.neg (K.add K.one (K.neg e)))) c') (K.mul (K.mul (K.mul z y) (K.mul z y)) c')) (K.mul (K.mul e (K.add (K.add a y) (K.neg K.one))) c')))
          (K.mul (K.add (K.add (K.mul (K.mul a z) (K.add (K.mul z y) (K.neg K.one))) K.one) (K.neg (K.mul z y))) c') := by
      unfold fo tw
      lib_ring
    rw [e1, g']
    lib_ring
end

section
variable (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (d n)) (w v : Nat → R)
  (hw : ∀ n, K.mul (w n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = h n) (hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one)

include hx hw in
/-- **summation by parts** -/
theorem abel : ∀ n, K.add (Hr K (fun i => K.mul (h i) (x i)) n) (K.mul (w n) (x n)) =
    K.add (K.mul (w 0) (x 0)) (Hr K (fun i => K.add (K.mul (w i) (d i)) (K.mul (x (i + 1)) (dh K w i))) n)
  | 0 => by
    show K.add K.zero (K.mul (w 0) (x 0)) = K.add (K.mul (w 0) (x 0)) K.zero
    generalize K.mul (w 0) (x 0) = y
    lib_ring
  | n + 1 => by
    have q := abel n
    have a : K.add (K.mul (h n) (x n)) (K.mul (w (n + 1)) (x (n + 1))) = K.add (K.mul (w n) (x n)) (K.add (K.mul (w n) (d n)) (K.mul (x (n + 1)) (dh K w n))) := by
      have e := hw n
      have k := hx n
      have t : K.mul (h n) (x n) = K.mul (w n) (K.add (x n) (K.add (K.neg (x (n + 1))) (d n))) := by
        rw [k]
        revert e
        generalize h n = z
        generalize w n = u
        generalize x n = y
        generalize d n = d
        intro e
        have f : K.mul u (K.add y (K.add (K.neg (K.add (K.mul (K.mul z z) y) d)) d)) = K.mul (K.mul u (K.add K.one (K.neg (K.mul z z)))) y := by lib_ring
        rw [f, e]
      rw [t]
      generalize x (n + 1) = y'
      generalize d n = d
      unfold dh
      generalize w (n + 1) = u'
      generalize w n = u
      generalize x n = y
      lib_ring
    show K.add (K.add (Hr K (fun i => K.mul (h i) (x i)) n) (K.mul (h n) (x n))) (K.mul (w (n + 1)) (x (n + 1))) =
      K.add (K.mul (w 0) (x 0)) (K.add (Hr K (fun i => K.add (K.mul (w i) (d i)) (K.mul (x (i + 1)) (dh K w i))) n) (K.add (K.mul (w n) (d n)) (K.mul (x (n + 1)) (dh K w n))))
    revert a q
    generalize Hr K (fun i => K.mul (h i) (x i)) n = s
    generalize Hr K (fun i => K.add (K.mul (w i) (d i)) (K.mul (x (i + 1)) (dh K w i))) n = t
    generalize K.add (K.mul (w n) (d n)) (K.mul (x (n + 1)) (dh K w n)) = u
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
theorem en1 (v0 : ∀ n, O.le K.zero (v n)) (n : Nat) : O.le (K.add (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.mul (x n) (x n))) (K.mul (x (n + 1)) (x (n + 1))))
    (K.add (K.mul (x n) (x n)) (K.mul (v n) (K.mul (d n) (d n)))) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (h n)) (v0 n))
    (TwistGap.sq0 K O (K.add (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (x n)) (K.neg (d n))))) ?_
  rw [hx]
  have e := hv n
  revert e
  generalize d n = d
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
/-- **the correction is bounded by its sources** -/
theorem ener (v0 : ∀ n, O.le K.zero (v n)) : ∀ n, O.le (K.add (Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (K.mul (x i) (x i))) n) (K.mul (x n) (x n)))
    (K.add (K.mul (x 0) (x 0)) (Hr K (fun i => K.mul (v i) (K.mul (d i) (d i))) n))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.add K.zero (K.mul (x 0) (x 0)) = K.add (K.mul (x 0) (x 0)) K.zero
      generalize K.mul (x 0) (x 0) = y
      lib_ring)
  | n + 1 => by
    have a := en1 K O h x d hx v hv v0 n
    have b := ener v0 n
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ b)) ?_
    show K.add (K.add (K.mul (x 0) (x 0)) (K.add (Hr K _ n) (K.mul (v n) (K.mul (d n) (d n)))))
      (K.neg (K.add (K.add (Hr K _ n) (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.mul (x n) (x n)))) (K.mul (x (n + 1)) (x (n + 1))))) = _
    generalize Hr K (fun i => K.mul (v i) (K.mul (d i) (d i))) n = s
    generalize Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (K.mul (x i) (x i))) n = t
    generalize K.mul (v n) (K.mul (d n) (d n)) = a1
    generalize K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.mul (x n) (x n)) = a2
    generalize K.mul (x (n + 1)) (x (n + 1)) = a3
    generalize K.mul (x n) (x n) = a4
    generalize K.mul (x 0) (x 0) = a5
    lib_ring

/-! ## sums -/

theorem Hr_sh (f : Nat → R) : ∀ n, Hr K f (n + 1) = K.add (f 0) (Hr K (fun i => f (i + 1)) n)
  | 0 => by
    show K.add K.zero (f 0) = K.add (f 0) K.zero
    generalize f 0 = y
    lib_ring
  | n + 1 => by
    show K.add (Hr K f (n + 1)) (f (n + 1)) = K.add (f 0) (K.add (Hr K (fun i => f (i + 1)) n) (f (n + 1)))
    rw [Hr_sh f n]
    lib_ring

theorem Hr_cg (f g : Nat → R) (e : ∀ i, f i = g i) : ∀ n, Hr K f n = Hr K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (Hr K f n) (f n) = K.add (Hr K g n) (g n)
    rw [Hr_cg f g e n, e]

theorem Hr_ad (f g : Nat → R) : ∀ n, Hr K (fun i => K.add (f i) (g i)) n = K.add (Hr K f n) (Hr K g n)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | n + 1 => by
    show K.add (Hr K (fun i => K.add (f i) (g i)) n) (K.add (f n) (g n)) = K.add (K.add (Hr K f n) (f n)) (K.add (Hr K g n) (g n))
    rw [Hr_ad f g n]
    lib_ring

theorem Hr_ml (c : R) (f : Nat → R) : ∀ n, Hr K (fun i => K.mul c (f i)) n = K.mul c (Hr K f n)
  | 0 => by
    show K.zero = K.mul c K.zero
    lib_ring
  | n + 1 => by
    show K.add (Hr K (fun i => K.mul c (f i)) n) (K.mul c (f n)) = K.mul c (K.add (Hr K f n) (f n))
    rw [Hr_ml c f n]
    lib_ring

variable (hd : ∀ n, d n = K.add (dh K h n) (K.neg (K.mul (K.add K.one (tw K)) (δ n))))

include hx hw hv hd in
/-- **gain and cost** -/
theorem net (v0 : ∀ n, O.le K.zero (v n)) (g0 : ∀ n, O.le K.zero (K.add K.one (K.neg (K.mul (h n) (h n))))) (c c' : R) (hc : K.mul c c' = K.one) (c0 : O.le K.zero c) (n : Nat) :
    O.le (K.add (K.mul (tw K) (K.add (Hr K (fun i => K.mul (h i) (x i)) n) (K.mul (w n) (x n)))) (K.mul (K.mul (tw K) (K.add K.one (tw K))) (Hr K (fun i => K.mul (w i) (δ i)) n)))
      (K.add (K.mul (tw K) (K.add (K.mul (w 0) (x 0)) (Hr K (fun i => K.mul (w i) (dh K h i)) n)))
        (K.add (K.mul c (K.add (K.mul (x 0) (x 0)) (Hr K (fun i => K.mul (v i) (K.mul (d i) (d i))) (n + 1))))
          (K.mul c' (Hr K (fun i => K.mul (v (i + 1)) (K.mul (dh K w i) (dh K w i))) n)))) := by
  have t0 : ∀ i, K.mul (K.mul c (K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1)))))) (K.mul c' (v (i + 1))) = K.one := fun i => by
    have e := hv (i + 1)
    revert e
    generalize K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1)))) = a
    generalize v (i + 1) = u
    intro e
    have f : K.mul (K.mul c a) (K.mul c' u) = K.mul (K.mul c c') (K.mul u a) := by lib_ring
    rw [f, hc, e]
    lib_ring
  have q := cst K O (fun i => K.mul c (K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1)))))) (fun i => K.mul c' (v (i + 1))) t0
    (fun i => O.mul_nonneg _ _ c0 (g0 (i + 1))) (fun i => x (i + 1)) (fun i => dh K w i) n
  rw [Hr_ad, Hr_ad] at q
  rw [Hr_cg K (fun i => K.mul (K.mul c (K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1)))))) (K.mul (x (i + 1)) (x (i + 1))))
      (fun i => K.mul c (K.mul (K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1))))) (K.mul (x (i + 1)) (x (i + 1))))) (fun i => by
        generalize K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1)))) = a
        generalize x (i + 1) = y
        lib_ring) n, Hr_ml] at q
  rw [Hr_cg K (fun i => K.mul (K.mul c' (v (i + 1))) (K.mul (dh K w i) (dh K w i))) (fun i => K.mul c' (K.mul (v (i + 1)) (K.mul (dh K w i) (dh K w i)))) (fun i => by
        generalize v (i + 1) = a
        generalize dh K w i = y
        lib_ring) n, Hr_ml] at q
  have en := ener K O h x d hx v hv v0 (n + 1)
  rw [Hr_sh K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (K.mul (x i) (x i))) n] at en
  have e0 := O.mul_nonneg _ _ (g0 0) (TwistGap.sq0 K O (x 0))
  have e1 := TwistGap.sq0 K O (x (n + 1))
  have m := O.mul_nonneg _ _ c0 (nn_add K O _ _ (to_sub K O _ _ en) (nn_add K O _ _ e0 e1))
  have a := abel K h x d hx w hw n
  rw [Hr_ad, Hr_cg K (fun i => K.mul (w i) (d i)) (fun i => K.add (K.mul (w i) (dh K h i)) (K.mul (K.neg (K.add K.one (tw K))) (K.mul (w i) (δ i)))) (fun i => by
        rw [hd]
        generalize dh K h i = y
        generalize w i = u
        generalize δ i = z
        generalize tw K = t
        lib_ring) n, Hr_ad, Hr_ml] at a
  rw [a]
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ q) m) ?_
  generalize Hr K (fun i => K.mul (x (i + 1)) (dh K w i)) n = s1
  generalize Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h (i + 1)) (h (i + 1))))) (K.mul (x (i + 1)) (x (i + 1)))) n = s2
  generalize Hr K (fun i => K.mul (v (i + 1)) (K.mul (dh K w i) (dh K w i))) n = s3
  generalize Hr K (fun i => K.mul (v i) (K.mul (d i) (d i))) (n + 1) = s4
  generalize Hr K (fun i => K.mul (w i) (dh K h i)) n = s5
  generalize Hr K (fun i => K.mul (w i) (δ i)) n = s6
  generalize K.mul (w 0) (x 0) = y1
  generalize K.mul (x (n + 1)) (x (n + 1)) = y2
  generalize K.mul (K.add K.one (K.neg (K.mul (h 0) (h 0)))) (K.mul (x 0) (x 0)) = y3
  generalize K.mul (x 0) (x 0) = y4
  unfold tw
  lib_ring
end

end TwNet
#print axioms TwNet.stp
#print axioms TwNet.abel
#print axioms TwNet.en1
#print axioms TwNet.ener
#print axioms TwNet.Hr_sh
#print axioms TwNet.Hr_cg
#print axioms TwNet.Hr_ad
#print axioms TwNet.Hr_ml
#print axioms TwNet.net
