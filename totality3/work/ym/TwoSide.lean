/-
  ym/TwoSide — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24): the first order of the cost of ym/TwoLoop is removed:
  the mean cost of a move is at most the mean of the second difference.
  For every index i (a pair of end points) the paths from x_i to y_i are moved by a⁺_i or, in the opposite direction, by a⁻_i, with the
  costs k⁺, k⁻, and k⁺ + k⁻ ≤ d at every step; d has no first order.  Z = Σ_i ν_i Vᵀ(x_i, y_i).
    kp_le     the cost summed along the paths is additive and monotone
    low       Vᵀ(x,y) − kp(k⁻) ≤ Vᵀ(a⁻x, a⁻y): the summed cost of a move is bounded below   (1 − c ≤ ex(−c))
    two_side  **if Σ_i ν_i Vᵀ(a⁻_i x_i, a⁻_i y_i) ≤ J Z and the mean of d is at most D, then
              ex(−(D + J − 1)) Z ≤ Σ_i ν_i Vᵀ(a⁺_i x_i, a⁺_i y_i)**
    pairs     for the pairs (p, q) of points with the paths of ym/TwoLoop:
              ex(−(D + J − 1)) Σ Vᵀ(p,p) Vᵀ(q,q) ≤ Σ Vᵀ(p,q)²
  J compares the weights of the ends of the opposite move with those of the ends themselves; J = 1 when that move of the ends keeps the
  weights.  Neither J nor D is bounded here for the kernel of a lattice slice.
  Finite sums over an ordered commutative ring with an exponential function.  Lean 4 core only, no axioms.
-/
import ym.TwoCost

namespace TwoSide

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean TwoLoop

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (w : A → R) (V : A → A → R) (l : List A) (ex : R → R)

/-- **the summed cost is additive and monotone** -/
theorem kp_le (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (k k' d : Nat → A → A → R) (h : ∀ t x y, O.le (K.add (k t x y) (k' t x y)) (d t x y)) : ∀ n t x y,
    O.le (K.add (kp K w V l k t n x y) (kp K w V l k' t n x y)) (kp K w V l d t n x y)
  | 0, t, x, y => by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (V0 x y) (to_sub K O _ _ (h t x y))) ?_
    show K.add (K.mul (d t x y) (V x y)) (K.neg (K.add (K.mul (k t x y) (V x y)) (K.mul (k' t x y) (V x y)))) = _
    lib_ring
  | n + 1, t, x, y => by
    show O.le (K.add (sm K _ l) (sm K _ l)) (sm K _ l)
    rw [← sm_ad]
    refine sm_mo K O _ _ l (fun z _ => ?_)
    have i := kp_le w0 V0 k k' d h n (t + 1) z y
    have p := pow_nn K O w V l w0 V0 n z y
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (V0 x z)) (nn_add K O _ _ (O.mul_nonneg _ _ p (to_sub K O _ _ (h t x z))) (to_sub K O _ _ i))) ?_
    generalize kp K w V l k (t + 1) n z y = q1
    generalize kp K w V l k' (t + 1) n z y = q2
    generalize kp K w V l d (t + 1) n z y = q3
    generalize pow K w V l n z y = f
    lib_ring

variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e1 : ex K.zero = K.one)

include w0 V0 e0 E tan e1 in
/-- **the cost of a move is bounded below** -/
theorem low (k : Nat → A → A → R) (a : Nat → A → A)
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (g K V ex k t x y) (V (a t x) (a (t + 1) y))) (n t : Nat) (x y : A) :
    O.le (K.add (pow K w V l n x y) (K.neg (kp K w V l k t n x y))) (pow K w V l n (a t x) (a (t + n + 1) y)) := by
  have r := O.le_trans _ _ _ (tangent K O w V l ex k w0 V0 e0 E tan n t x y K.zero) (gp_le K O w V l ex k w0 V0 e0 a ia h n t x y)
  have z : K.neg K.zero = K.zero := by lib_ring
  rw [z, e1] at r
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.le_refl K.zero) ?_) r
  generalize pow K w V l n x y = f
  generalize kp K w V l k t n x y = u
  lib_ring

variable {I : Type} (ν : I → R) (L : List I) (X Y : I → A) (kf kb d : I → Nat → A → A → R) (af ab : I → Nat → A → A)

include w0 V0 e0 E tan e1 in
/-- **the first order is removed** -/
theorem two_side (n0 : ∀ i, O.le K.zero (ν i))
    (ia : ∀ i t (f : A → R), sm K (fun z => K.mul (w z) (f (af i t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ i t (f : A → R), sm K (fun z => K.mul (w z) (f (ab i t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (hf : ∀ i t x y, O.le (g K V ex (kf i) t x y) (V (af i t x) (af i (t + 1) y)))
    (hb : ∀ i t x y, O.le (g K V ex (kb i) t x y) (V (ab i t x) (ab i (t + 1) y)))
    (hd : ∀ i t x y, O.le (K.add (kf i t x y) (kb i t x y)) (d i t x y)) (n : Nat) (D J : R)
    (hJ : O.le (sm K (fun i => K.mul (ν i) (pow K w V l n (ab i 0 (X i)) (ab i (0 + n + 1) (Y i)))) L) (K.mul J (sm K (fun i => K.mul (ν i) (pow K w V l n (X i) (Y i))) L)))
    (hD : O.le (sm K (fun i => K.mul (ν i) (kp K w V l (d i) 0 n (X i) (Y i))) L) (K.mul D (sm K (fun i => K.mul (ν i) (pow K w V l n (X i) (Y i))) L))) :
    O.le (K.mul (ex (K.neg (K.add D (K.add J (K.neg K.one))))) (sm K (fun i => K.mul (ν i) (pow K w V l n (X i) (Y i))) L))
      (sm K (fun i => K.mul (ν i) (pow K w V l n (af i 0 (X i)) (af i (0 + n + 1) (Y i)))) L) := by
  -- Z − K⁻ ≤ J Z
  have b := sm_mo K O (fun i => K.add (K.mul (ν i) (pow K w V l n (X i) (Y i))) (K.mul (K.neg K.one) (K.mul (ν i) (kp K w V l (kb i) 0 n (X i) (Y i)))))
    (fun i => K.mul (ν i) (pow K w V l n (ab i 0 (X i)) (ab i (0 + n + 1) (Y i)))) L (fun i _ =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (n0 i) (to_sub K O _ _ (low K O w V l ex w0 V0 e0 E tan e1 (kb i) (ab i) (ib i) (hb i) n 0 (X i) (Y i)))) (by lib_ring))
  rw [sm_ad, sm_sc] at b
  have B := to_sub K O _ _ (O.le_trans _ _ _ b hJ)
  -- K⁺ + K⁻ ≤ D Z
  have c := sm_mo K O (fun i => K.add (K.mul (ν i) (kp K w V l (kf i) 0 n (X i) (Y i))) (K.mul (ν i) (kp K w V l (kb i) 0 n (X i) (Y i))))
    (fun i => K.mul (ν i) (kp K w V l (d i) 0 n (X i) (Y i))) L (fun i _ =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (n0 i) (to_sub K O _ _ (kp_le K O w V l w0 V0 (kf i) (kb i) (d i) (hd i) n 0 (X i) (Y i)))) (by lib_ring))
  rw [sm_ad] at c
  have C := to_sub K O _ _ (O.le_trans _ _ _ c hD)
  -- Jensen over the indices
  have r := sm_mo K O (fun i => K.mul (ex (K.neg (K.add D (K.add J (K.neg K.one))))) (K.add (K.mul (K.add K.one (K.add D (K.add J (K.neg K.one)))) (K.mul (ν i) (pow K w V l n (X i) (Y i))))
      (K.mul (K.neg K.one) (K.mul (ν i) (kp K w V l (kf i) 0 n (X i) (Y i))))))
    (fun i => K.mul (ν i) (pow K w V l n (af i 0 (X i)) (af i (0 + n + 1) (Y i)))) L (fun i _ => by
      have q := O.le_trans _ _ _ (tangent K O w V l ex (kf i) w0 V0 e0 E tan n 0 (X i) (Y i) (K.add D (K.add J (K.neg K.one)))) (gp_le K O w V l ex (kf i) w0 V0 e0 (af i) (ia i) (hf i) n 0 (X i) (Y i))
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (n0 i) (to_sub K O _ _ q)) ?_
      generalize ex (K.neg (K.add D (K.add J (K.neg K.one)))) = p
      lib_ring)
  rw [sm_sc, sm_ad, sm_sc, sm_sc] at r
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (e0 (K.neg (K.add D (K.add J (K.neg K.one))))) (nn_add K O _ _ B C)) ?_) r
  generalize ex (K.neg (K.add D (K.add J (K.neg K.one)))) = p
  generalize sm K (fun i => K.mul (ν i) (pow K w V l n (X i) (Y i))) L = z
  generalize sm K (fun i => K.mul (ν i) (kp K w V l (kf i) 0 n (X i) (Y i))) L = u
  generalize sm K (fun i => K.mul (ν i) (kp K w V l (kb i) 0 n (X i) (Y i))) L = v
  lib_ring

end

/-! ## pairs of points -/

section
variable {A : Type} (w : A → R) (V : A → A → R) (l : List A) (ex : R → R)

/-- **the overlaps of the pairs of points** -/
theorem pairs (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e1 : ex K.zero = K.one)
    (L : List (A × A)) (kf kb d : A × A → Nat → A × A → A × A → R) (af ab : A × A → Nat → A × A → A × A)
    (ia : ∀ i t (f : A × A → R), sm K (fun z => K.mul (w2 K w z) (f (af i t z))) (prs l l) = sm K (fun z => K.mul (w2 K w z) (f z)) (prs l l))
    (ib : ∀ i t (f : A × A → R), sm K (fun z => K.mul (w2 K w z) (f (ab i t z))) (prs l l) = sm K (fun z => K.mul (w2 K w z) (f z)) (prs l l))
    (hf : ∀ i t x y, O.le (g K (V2 K V) ex (kf i) t x y) (V2 K V (af i t x) (af i (t + 1) y)))
    (hb : ∀ i t x y, O.le (g K (V2 K V) ex (kb i) t x y) (V2 K V (ab i t x) (ab i (t + 1) y)))
    (hd : ∀ i t x y, O.le (K.add (kf i t x y) (kb i t x y)) (d i t x y)) (n : Nat) (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (es : ∀ p, af p 0 p = p) (et : ∀ p : A × A, af p (0 + n + 1) p = (p.2, p.1)) (D J : R)
    (hJ : O.le (sm K (fun p => K.mul (w2 K w p) (pow K (w2 K w) (V2 K V) (prs l l) n (ab p 0 p) (ab p (0 + n + 1) p))) L) (K.mul J (sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.1) (pow K w V l n p.2 p.2))) L)))
    (hD : O.le (sm K (fun p => K.mul (w2 K w p) (kp K (w2 K w) (V2 K V) (prs l l) (d p) 0 n p p)) L) (K.mul D (sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.1) (pow K w V l n p.2 p.2))) L))) :
    O.le (K.mul (ex (K.neg (K.add D (K.add J (K.neg K.one))))) (sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.1) (pow K w V l n p.2 p.2))) L))
      (sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) L) := by
  have z : sm K (fun p => K.mul (w2 K w p) (pow K (w2 K w) (V2 K V) (prs l l) n p p)) L = sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.1) (pow K w V l n p.2 p.2))) L :=
    sm_cg K _ _ (fun p => by rw [pow_two]) L
  have z' : sm K (fun p => K.mul (w2 K w p) (pow K (w2 K w) (V2 K V) (prs l l) n (af p 0 p) (af p (0 + n + 1) p))) L = sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) L :=
    sm_cg K _ _ (fun p => by
      rw [es p, et p, pow_two]
      show K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.2 p.1)) = _
      rw [sn p.2 p.1]) L
  rw [← z, ← z']
  exact two_side K O (w2 K w) (V2 K V) (prs l l) ex (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (fun p q => O.mul_nonneg _ _ (V0 _ _) (V0 _ _)) e0 E tan e1 (w2 K w) L (fun p => p) (fun p => p)
    kf kb d af ab (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) ia ib hf hb hd n D J (by rw [z]; exact hJ) (by rw [z]; exact hD)

end

end TwoSide

#print axioms TwoSide.kp_le
#print axioms TwoSide.low
#print axioms TwoSide.two_side
#print axioms TwoSide.pairs
