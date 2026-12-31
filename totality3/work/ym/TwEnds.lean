/-
  ym/TwEnds — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 41): the terms of first order of a chain whose mass
  changes belong to its two ends.
  h is the inverse rate, v = 1/(1 − h²), w = h v, t = h' − h.
    first    **2 w' t = (1 − v (1 − h'²)) + (v' t² + v v' (t (h + h'))²)**, and v (1 − h'²) = v/v'
    inv      E(1 − y) ≤ r for y r = 1
    ends     **(Π_{i<n} (G_i + x_i))² E(2 Φ_n) v_0 ≤ (Π_{i<n} G_i)² v_n E(2 Φ_0 + Σ_{i<n} (z_i + second order))** when
             2 (h_i x_i + Φ_{i+1}) ≤ 2 Φ_i + 2 w_{i+1} t_i + z_i at every site
    det      the determinant of ym/TwNet is at most Π (G_i + x_i)
    chain    **both together for the potential of ym/TwPot and the terms of ym/TwLead.lead**: z contains the gain −3 u' δ and the cost
  So the determinant is at most the product of the local rates times the square root of v_n / v_0, times E of half the sum of gain, cost and terms of second
  order.  HYPOTHESIS: a function E with E(a + b) = E(a) E(b), E(0) = 1, 1 + a ≤ E(a) and E ≥ 0, the exponential function of the real numbers.
  Over every ordered commutative ring with such an E; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwLead

namespace TwEnds

open YMChain QBinom UVRec GaussLoss GaussSum
open TwLog (Hr)
open TwGroup (mul2)
open TwAdia (Pr)
open TwPiv (C)
open TwPot (Ph tm)
open TwLead (Kc)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the term of first order** -/
theorem first (h h' v v' : R) (hv : K.mul v (K.add K.one (K.neg (K.mul h h))) = K.one) (hv' : K.mul v' (K.add K.one (K.neg (K.mul h' h'))) = K.one) :
    K.mul (tw K) (K.mul (K.mul h' v') (K.add h' (K.neg h))) =
      K.add (K.add K.one (K.neg (K.mul v (K.add K.one (K.neg (K.mul h' h'))))))
        (K.add (K.mul v' (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h)))) (K.mul (K.mul v v') (K.mul (K.mul (K.add h' (K.neg h)) (K.add h h')) (K.mul (K.add h' (K.neg h)) (K.add h h'))))) := by
  have e1 : K.mul v (K.add K.one (K.neg (K.mul h' h'))) = K.add K.one (K.neg (K.mul v (K.mul (K.add h' (K.neg h)) (K.add h h')))) := by
    have q : K.mul v (K.add K.one (K.neg (K.mul h' h'))) = K.add (K.mul v (K.add K.one (K.neg (K.mul h h)))) (K.neg (K.mul v (K.mul (K.add h' (K.neg h)) (K.add h h')))) := by lib_ring
    rw [q, hv]
  have e2 : K.mul (K.mul v v') (K.mul (K.mul (K.add h' (K.neg h)) (K.add h h')) (K.mul (K.add h' (K.neg h)) (K.add h h'))) =
      K.mul (K.add (K.mul v' (K.mul v (K.add K.one (K.neg (K.mul h h))))) (K.neg (K.mul v (K.mul v' (K.add K.one (K.neg (K.mul h' h'))))))) (K.mul (K.add h' (K.neg h)) (K.add h h')) := by lib_ring
  rw [e1, e2, hv, hv']
  unfold tw
  lib_ring

variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))

include Ea E1 En in
theorem mon (a b : R) (h : O.le a b) : O.le (E a) (E b) := by
  have e : b = K.add a (K.add b (K.neg a)) := by lib_ring
  have p := O.mul_nonneg _ _ (En a) (O.le_trans _ _ _ (to_sub K O _ _ h) (R2aAbs.leq K O _ _ (rfl : K.add b (K.neg a) = K.add b (K.neg a))))
  have q := O.mul_nonneg _ _ (En a) (to_sub K O _ _ (E1 (K.add b (K.neg a))))
  rw [e, Ea]
  refine of_cert K O _ _ _ (nn_add K O _ _ p q) ?_
  generalize E (K.add b (K.neg a)) = y
  generalize E a = z
  lib_ring

include Ea E0 E1 En in
/-- **a ratio of ends** -/
theorem inv (y r : R) (r0 : O.le K.zero r) (hr : K.mul y r = K.one) : O.le (E (K.add K.one (K.neg y))) r := by
  have a := E1 (K.add y (K.neg K.one))
  have e : K.mul (E (K.add K.one (K.neg y))) (E (K.add y (K.neg K.one))) = K.one := by
    rw [← Ea]
    have z : K.add (K.add K.one (K.neg y)) (K.add y (K.neg K.one)) = K.zero := by lib_ring
    rw [z, E0]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (En (K.add K.one (K.neg y))) r0) (to_sub K O _ _ a)) ?_
  revert e
  generalize E (K.add K.one (K.neg y)) = p
  generalize E (K.add y (K.neg K.one)) = q
  intro e
  have f : K.mul (K.mul p r) (K.add q (K.neg (K.add K.one (K.add y (K.neg K.one))))) = K.add (K.mul (K.mul p q) r) (K.neg (K.mul p (K.mul y r))) := by lib_ring
  rw [f, e, hr]
  lib_ring

/-! ## along the chain -/

variable (G h v x Φ z : Nat → R)

/-- h_{n+1} − h_n -/
def dt (n : Nat) : R := K.add (h (n + 1)) (K.neg (h n))
/-- the terms of second order of the first-order sum -/
def so (n : Nat) : R := K.add (K.mul (v (n + 1)) (K.mul (dt K h n) (dt K h n)))
  (K.mul (K.mul (v n) (v (n + 1))) (K.mul (K.mul (dt K h n) (K.add (h n) (h (n + 1)))) (K.mul (dt K h n) (K.add (h n) (h (n + 1))))))
/-- the product of the local rates -/
def Pg : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (G n) (Pg n)

variable (h0 : ∀ n, O.le K.zero (h n)) (v0 : ∀ n, O.le K.zero (v n)) (gh : ∀ n, K.mul (h n) (G n) = K.one) (g1 : ∀ n, O.le K.zero (K.add (G n) (x n)))
  (hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one)
  (hs : ∀ n, O.le (K.mul (tw K) (K.add (K.mul (h n) (x n)) (Φ (n + 1)))) (K.add (K.add (K.mul (tw K) (Φ n)) (K.mul (tw K) (K.mul (K.mul (h (n + 1)) (v (n + 1))) (dt K h n)))) (z n)))

include Ea E0 E1 En h0 v0 gh g1 hv hs in
/-- one site -/
theorem site (n : Nat) : O.le (K.mul (K.mul (K.add (G n) (x n)) (K.add (G n) (x n))) (E (K.mul (tw K) (Φ (n + 1)))))
    (K.mul (K.mul (K.mul (G n) (G n)) (K.mul (E (K.mul (tw K) (Φ n))) (E (K.add (z n) (so K h v n))))) (K.mul (v (n + 1)) (K.add K.one (K.neg (K.mul (h n) (h n)))))) := by
  have a1 : O.le K.zero (K.add K.one (K.mul (h n) (x n))) := by
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ (h0 n) (g1 n)) (R2aAbs.leq K O _ _ ?_)
    have e : K.mul (h n) (K.add (G n) (x n)) = K.add (K.mul (h n) (G n)) (K.mul (h n) (x n)) := by lib_ring
    rw [e, gh]
  have a2 := mul2 K O _ _ _ _ a1 a1 (E1 (K.mul (h n) (x n))) (E1 (K.mul (h n) (x n)))
  have e1 : K.mul (K.add (G n) (x n)) (K.add (G n) (x n)) = K.mul (K.mul (G n) (G n)) (K.mul (K.add K.one (K.mul (h n) (x n))) (K.add K.one (K.mul (h n) (x n)))) := by
    have e : K.add (G n) (x n) = K.mul (G n) (K.add K.one (K.mul (h n) (x n))) := by
      have f : K.mul (G n) (K.add K.one (K.mul (h n) (x n))) = K.add (G n) (K.mul (K.mul (h n) (G n)) (x n)) := by lib_ring
      rw [f, gh]
      lib_ring
    rw [e]
    generalize K.add K.one (K.mul (h n) (x n)) = y
    lib_ring
  have G2 := TwistGap.sq0 K O (G n)
  have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ G2 (En (K.mul (tw K) (Φ (n + 1))))) (to_sub K O _ _ a2)
  have m := hs n
  rw [show K.mul (tw K) (K.mul (K.mul (h (n + 1)) (v (n + 1))) (dt K h n)) = K.add (K.add K.one (K.neg (K.mul (v n) (K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))))))) (so K h v n)
    from first K (h n) (h (n + 1)) (v n) (v (n + 1)) (hv n) (hv (n + 1))] at m
  have m2 := mon K O E Ea E1 En _ _ m
  have k0 : O.le K.zero (K.mul (v (n + 1)) (K.add K.one (K.neg (K.mul (h n) (h n))))) := by
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ (v0 (n + 1)) (O.mul_nonneg _ _ (v0 n) (TwistGap.sq0 K O (K.add K.one (K.neg (K.mul (h n) (h n))))))) (R2aAbs.leq K O _ _ ?_)
    have f : K.mul (v (n + 1)) (K.mul (v n) (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.add K.one (K.neg (K.mul (h n) (h n)))))) =
        K.mul (v (n + 1)) (K.mul (K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n))))) (K.add K.one (K.neg (K.mul (h n) (h n))))) := by
      generalize K.add K.one (K.neg (K.mul (h n) (h n))) = y
      lib_ring
    rw [f, hv]
    generalize K.add K.one (K.neg (K.mul (h n) (h n))) = y
    lib_ring
  have i := inv K O E Ea E0 E1 En (K.mul (v n) (K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))))) _ k0 (by
    have f : K.mul (K.mul (v n) (K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))))) (K.mul (v (n + 1)) (K.add K.one (K.neg (K.mul (h n) (h n))))) =
        K.mul (K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n))))) (K.mul (v (n + 1)) (K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))))) := by
      generalize K.add K.one (K.neg (K.mul (h n) (h n))) = y
      generalize K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))) = y'
      lib_ring
    rw [f, hv, hv]
    lib_ring)
  have l : K.mul (tw K) (K.add (K.mul (h n) (x n)) (Φ (n + 1))) = K.add (K.add (K.mul (h n) (x n)) (K.mul (h n) (x n))) (K.mul (tw K) (Φ (n + 1))) := by
    unfold tw
    lib_ring
  have r : ∀ a b c d : R, K.add (K.add a (K.add b c)) d = K.add (K.add a (K.add d c)) b := fun a b c d => by lib_ring
  rw [l, r, Ea (K.add (K.mul (h n) (x n)) (K.mul (h n) (x n))) (K.mul (tw K) (Φ (n + 1))), Ea (K.mul (h n) (x n)) (K.mul (h n) (x n)),
    Ea (K.add (K.mul (tw K) (Φ n)) (K.add (z n) (so K h v n))) (K.add K.one (K.neg (K.mul (v n) (K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))))))),
    Ea (K.mul (tw K) (Φ n)) (K.add (z n) (so K h v n))] at m2
  have q := O.mul_nonneg _ _ G2 (to_sub K O _ _ m2)
  have s := O.mul_nonneg _ _ (O.mul_nonneg _ _ G2 (O.mul_nonneg _ _ (En (K.mul (tw K) (Φ n))) (En (K.add (z n) (so K h v n))))) (to_sub K O _ _ i)
  rw [e1]
  refine of_cert K O _ _ _ (nn_add K O _ _ p (nn_add K O _ _ q s)) ?_
  generalize K.mul (v (n + 1)) (K.add K.one (K.neg (K.mul (h n) (h n)))) = b1
  generalize E (K.add K.one (K.neg (K.mul (v n) (K.add K.one (K.neg (K.mul (h (n + 1)) (h (n + 1)))))))) = b2
  generalize E (K.add (z n) (so K h v n)) = b3
  generalize E (K.mul (tw K) (Φ n)) = b4
  generalize E (K.mul (tw K) (Φ (n + 1))) = b5
  generalize E (K.mul (h n) (x n)) = b6
  generalize K.add K.one (K.mul (h n) (x n)) = b7
  generalize K.mul (G n) (G n) = b8
  lib_ring

include Ea E0 E1 En h0 v0 gh g1 hv hs in
/-- **the two ends** -/
theorem ends : ∀ n, O.le (K.mul (K.mul (K.mul (Pr K G x n) (Pr K G x n)) (E (K.mul (tw K) (Φ n)))) (v 0))
    (K.mul (K.mul (K.mul (Pg K G n) (Pg K G n)) (v n)) (E (K.add (K.mul (tw K) (Φ 0)) (Hr K (fun i => K.add (z i) (so K h v i)) n))))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (K.mul (K.mul K.one K.one) (E (K.mul (tw K) (Φ 0)))) (v 0) = K.mul (K.mul (K.mul K.one K.one) (v 0)) (E (K.add (K.mul (tw K) (Φ 0)) K.zero))
      have e : K.add (K.mul (tw K) (Φ 0)) K.zero = K.mul (tw K) (Φ 0) := by
        generalize K.mul (tw K) (Φ 0) = y
        lib_ring
      rw [e]
      generalize E (K.mul (tw K) (Φ 0)) = y
      lib_ring)
  | n + 1 => by
    have a := ends n
    have b := site K O E Ea E0 E1 En G h v x Φ z h0 v0 gh g1 hv hs n
    have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (Pr K G x n)) (v0 0)) (to_sub K O _ _ b)
    have k0 : O.le K.zero (K.mul (v (n + 1)) (K.add K.one (K.neg (K.mul (h n) (h n))))) := by
      refine O.le_trans _ _ _ (O.mul_nonneg _ _ (v0 (n + 1)) (O.mul_nonneg _ _ (v0 n) (TwistGap.sq0 K O (K.add K.one (K.neg (K.mul (h n) (h n))))))) (R2aAbs.leq K O _ _ ?_)
      have f : K.mul (v (n + 1)) (K.mul (v n) (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (K.add K.one (K.neg (K.mul (h n) (h n)))))) =
          K.mul (v (n + 1)) (K.mul (K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n))))) (K.add K.one (K.neg (K.mul (h n) (h n))))) := by
        generalize K.add K.one (K.neg (K.mul (h n) (h n))) = y
        lib_ring
      rw [f, hv]
      generalize K.add K.one (K.neg (K.mul (h n) (h n))) = y
      lib_ring
    have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (G n)) (En (K.add (z n) (so K h v n)))) k0) (to_sub K O _ _ a)
    refine of_cert K O _ _ _ (nn_add K O _ _ p q) ?_
    show K.add (K.mul (K.mul (K.mul (K.mul (G n) (Pg K G n)) (K.mul (G n) (Pg K G n))) (v (n + 1))) (E (K.add (K.mul (tw K) (Φ 0)) (K.add (Hr K (fun i => K.add (z i) (so K h v i)) n) (K.add (z n) (so K h v n))))))
      (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (G n) (x n)) (Pr K G x n)) (K.mul (K.add (G n) (x n)) (Pr K G x n))) (E (K.mul (tw K) (Φ (n + 1))))) (v 0))) = _
    have r : ∀ a b c : R, K.add a (K.add b c) = K.add (K.add a b) c := fun a b c => by lib_ring
    rw [r (K.mul (tw K) (Φ 0)), Ea (K.add (K.mul (tw K) (Φ 0)) (Hr K (fun i => K.add (z i) (so K h v i)) n))]
    have e := hv n
    revert e
    generalize E (K.add (K.mul (tw K) (Φ 0)) (Hr K (fun i => K.add (z i) (so K h v i)) n)) = b2
    generalize E (K.add (z n) (so K h v n)) = b3
    generalize E (K.mul (tw K) (Φ n)) = b4
    generalize E (K.mul (tw K) (Φ (n + 1))) = b5
    generalize K.add K.one (K.neg (K.mul (h n) (h n))) = b6
    generalize Pr K G x n = b7
    generalize Pg K G n = b8
    generalize K.add (G n) (x n) = b9
    generalize v (n + 1) = v'
    generalize v n = vn
    generalize v 0 = vo
    generalize G n = g
    intro e
    have f : K.mul (K.mul (K.mul (K.mul g b8) (K.mul g b8)) v') (K.mul b2 b3) = K.mul (K.mul (K.mul (K.mul (K.mul g b8) (K.mul g b8)) v') (K.mul b2 b3)) (K.mul vn b6) := by
      rw [e]
      lib_ring
    rw [f]
    lib_ring

/-! ## the determinant -/

variable (p b : Nat → R)

theorem det (h1 : O.le K.zero K.one) (r1 : ∀ n, O.le K.one (K.add (G n) (x n))) (C0 : ∀ n, O.le K.zero (C K p b n))
    (st : ∀ n, O.le (C K p b (n + 1)) (K.mul (K.add (G n) (x n)) (C K p b n))) : ∀ n, O.le (C K p b n) (Pr K G x n)
  | 0 => O.le_refl _
  | n + 1 => O.le_trans _ _ _ (st n) (mul2 K O _ _ _ _ (O.le_trans _ _ _ h1 (r1 n)) (C0 n) (O.le_refl _) (det h1 r1 C0 st n))

variable (g u D δ : Nat → R) (k M s T : R)

/-- gain, cost and the terms of second order in δ of one site, twice -/
def zz (n : Nat) : R := K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul (u (n + 1)) (δ n))))
  (K.add (K.mul (K.add (K.mul (K.mul (fo K) T) (K.add (K.mul (u n) (K.mul (u n) (u n))) (K.mul (Kc K k M) (K.mul (u n) (u n))))) (K.mul (u (n + 1)) (u (n + 1)))) (K.mul (dt K h n) (dt K h n)))
    (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul (u (n + 1)) (u (n + 1))))
      (K.mul (K.add K.one (tw K)) (K.mul (g n) (K.mul (K.mul (u (n + 1)) (u (n + 1))) (K.mul (u (n + 1)) (u (n + 1))))))) (K.mul (δ n) (δ n))))

include Ea E0 E1 En in
/-- **gain and cost of a chain in the exponent** -/
theorem chain (h1 : O.le K.zero K.one) (g0 : ∀ n, O.le K.zero (g n)) (hM : ∀ n, O.le (g n) M) (h0 : ∀ n, O.le K.zero (h n)) (u0 : ∀ n, O.le K.zero (u n)) (v0 : ∀ n, O.le K.zero (v n))
    (gh : ∀ n, K.mul (h n) (K.add K.one (g n)) = K.one) (hu : ∀ n, K.mul (u n) (g n) = K.one) (hv : ∀ n, K.mul (v n) (K.add K.one (K.neg (K.mul (h n) (h n)))) = K.one)
    (slow : ∀ n, O.le (K.mul (u (n + 1)) (u (n + 1))) (K.mul (K.add K.one (g n)) (K.mul (u n) (u n)))) (hs : K.mul (fo K) s = K.one) (s0 : O.le K.zero s)
    (hk : k = K.add M (K.add K.one (tw K))) (T0 : O.le K.zero T) (hT : K.mul (K.add K.one (tw K)) T = K.one) (d0 : ∀ n, O.le K.zero (δ n))
    (hD : ∀ n, D n = K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n))))
    (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (D n)) (r1 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (x n)))
    (C0 : ∀ n, O.le K.zero (C K p b n)) (st : ∀ n, O.le (C K p b (n + 1)) (K.mul (K.add (K.add K.one (g n)) (x n)) (C K p b n))) (n : Nat) :
    O.le (K.mul (K.mul (K.mul (C K p b n) (C K p b n)) (E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)))) (v 0))
      (K.mul (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (v n))
        (E (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n)))) := by
  have a := det K O (fun i => K.add K.one (g i)) x p b h1 r1 C0 st n
  have a2 := mul2 K O _ _ _ _ (C0 n) (C0 n) a a
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  refine O.le_trans _ _ _ ?_ (ends K O E Ea E0 E1 En (fun i => K.add K.one (g i)) h v x (Ph K u (fun i => K.mul (h i) (v i)) x s) (zz K h g u δ k M T) h0 v0 gh
    (fun i => O.le_trans _ _ _ h1 (r1 i)) hv (fun i => ?_) n)
  · refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (En (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n))) (v0 0)) (to_sub K O _ _ a2)) ?_
    generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)) = y
    generalize Pr K (fun i => K.add K.one (g i)) x n = y'
    lib_ring
  · have q := TwPot.step K O g h u v (fun i => K.mul (h i) (v i)) x D T s h1 hT hs s0 g0 h0 gh hu hv (fun _ => rfl) slow hx i
    have l := TwLead.lead K O (g i) (g (i + 1)) (h i) (h (i + 1)) (u i) (u (i + 1)) (v i) (v (i + 1)) k M s h1 (g0 i) (g0 (i + 1)) (hM i) (hM (i + 1)) (h0 i) (h0 (i + 1))
      (u0 i) (u0 (i + 1)) (v0 i) (v0 (i + 1)) (gh i) (gh (i + 1)) (hu i) (hu (i + 1)) (hv i) (hv (i + 1)) (slow i) hs hk (K.mul (h (i + 1)) (v (i + 1))) (δ i) T (d0 i) T0 hT rfl
    rw [← TwLead.same K g h u v (fun i => K.mul (h i) (v i)) D T s (δ i) i (hD i)] at l
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ t0 (to_sub K O _ _ q)) (to_sub K O _ _ l)) ?_
    unfold zz dt
    generalize tm K g h u v (fun i => K.mul (h i) (v i)) D T s i = y1
    generalize Ph K u (fun i => K.mul (h i) (v i)) x s i = y2
    generalize Ph K u (fun i => K.mul (h i) (v i)) x s (i + 1) = y3
    generalize K.mul (h i) (x i) = y4
    generalize K.mul (K.mul (h (i + 1)) (v (i + 1))) (K.add (h (i + 1)) (K.neg (h i))) = y5
    generalize K.mul (K.add (h (i + 1)) (K.neg (h i))) (K.add (h (i + 1)) (K.neg (h i))) = y6
    generalize K.mul (K.mul (fo K) T) (K.add (K.mul (u i) (K.mul (u i) (u i))) (K.mul (Kc K k M) (K.mul (u i) (u i)))) = y7
    generalize tw K = t
    lib_ring

end TwEnds
#print axioms TwEnds.first
#print axioms TwEnds.mon
#print axioms TwEnds.inv
#print axioms TwEnds.site
#print axioms TwEnds.ends
#print axioms TwEnds.det
#print axioms TwEnds.chain
