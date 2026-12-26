/-
  ym/PathMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 21): moving a path to both sides when the cost of a step
  depends on the configuration: only the mean of the cost over the paths enters.
  V is a kernel on weighted points, a_t and b_t maps of the points which keep the weighted sum, k_t(x,y) the cost of the step t.
    gp        the power of the kernels ex(−k_t) V
    kp        the cost summed along the paths: kp / pow is the mean of the total cost over the paths from x to y
    sq        gp² ≤ Vⁿ(a x, a y) Vⁿ(b x, b y) when (ex(−k_t) V)² ≤ V(a_t x, a_{t+1} y) V(b_t x, b_{t+1} y) for every step
    tangent   gp ≥ ex(−m) ((1 + m) Vⁿ − kp) for every m   (Jensen along the path)
    mean      **if the mean cost of the paths from x to y is at most m, then
              ex(−m)² Vⁿ(x,y)² ≤ Vⁿ(a_0 x, a_T y) Vⁿ(b_0 x, b_T y)**
  ym/PathShift is the case of a cost which does not depend on the points.  A bound of the mean cost for the kernel of a lattice slice is
  not proved here.
  Finite sums over an ordered commutative ring with Rt and an exponential function.  Lean 4 core only, no axioms.
-/
import ym.CurlMove

namespace PathMean

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (w : A → R) (V : A → A → R) (l : List A) (ex : R → R) (k : Nat → A → A → R)

/-- the kernel of the step t with its cost -/
def g (t : Nat) (x y : A) : R := K.mul (ex (K.neg (k t x y))) (V x y)

/-- the power of the kernels with cost, from the step t -/
def gp : Nat → Nat → A → A → R
  | t, 0, x, y => g K V ex k t x y
  | t, n + 1, x, y => sm K (fun z => K.mul (w z) (K.mul (g K V ex k t x z) (gp (t + 1) n z y))) l

/-- the cost summed along the paths, from the step t -/
def kp : Nat → Nat → A → A → R
  | t, 0, x, y => K.mul (k t x y) (V x y)
  | t, n + 1, x, y => sm K (fun z => K.mul (w z) (K.mul (V x z) (K.add (K.mul (k t x z) (pow K w V l n z y)) (kp (t + 1) n z y)))) l

variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u))

include V0 e0 in
theorem g_nn (t : Nat) (x y : A) : O.le K.zero (g K V ex k t x y) := O.mul_nonneg _ _ (e0 _) (V0 x y)

include w0 V0 e0 in
theorem gp_nn : ∀ n t x y, O.le K.zero (gp K w V l ex k t n x y)
  | 0, t, x, y => g_nn K O V ex k V0 e0 t x y
  | n + 1, t, x, y => sm_nn K O _ l (fun z _ => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g_nn K O V ex k V0 e0 t x z) (gp_nn n (t + 1) z y)))

include w0 V0 e0 in
/-- **the square of the power with cost** -/
theorem sq (rt : Rt K O) (h1 : O.le K.zero K.one) (a b : Nat → A → A)
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (b t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (K.mul (g K V ex k t x y) (g K V ex k t x y)) (K.mul (V (a t x) (a (t + 1) y)) (V (b t x) (b (t + 1) y)))) : ∀ n t x y,
    O.le (K.mul (gp K w V l ex k t n x y) (gp K w V l ex k t n x y))
      (K.mul (pow K w V l n (a t x) (a (t + n + 1) y)) (pow K w V l n (b t x) (b (t + n + 1) y)))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    have ea : pow K w V l (n + 1) (a t x) (a (t + 1 + n + 1) y) =
        sm K (fun z => K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y)))) l :=
      (ia (t + 1) (fun z => K.mul (V (a t x) z) (pow K w V l n z (a (t + 1 + n + 1) y)))).symm
    have eb : pow K w V l (n + 1) (b t x) (b (t + 1 + n + 1) y) =
        sm K (fun z => K.mul (w z) (K.mul (V (b t x) (b (t + 1) z)) (pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y)))) l :=
      (ib (t + 1) (fun z => K.mul (V (b t x) z) (pow K w V l n z (b (t + 1 + n + 1) y)))).symm
    rw [ea, eb]
    have P := pow_nn K O w V l w0 V0 n
    have c := cs_ab K O rt K.one h1 (fun z => K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y)))
      (fun z => K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y))))
      (fun z => K.mul (w z) (K.mul (V (b t x) (b (t + 1) z)) (pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y))))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g_nn K O V ex k V0 e0 t x z) (gp_nn K O w V l ex k w0 V0 e0 n (t + 1) z y)))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _))) (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _)))
      (fun z => by
        have s := h t x z
        have i := sq rt h1 a b ia ib h n (t + 1) z y
        have p1 := O.mul_nonneg _ _ (V0 (a t x) (a (t + 1) z)) (V0 (b t x) (b (t + 1) z))
        have p2 := TwistGap.sq0 K O (gp K w V l ex k (t + 1) n z y)
        show O.le (K.mul K.one (K.mul (K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y))) (K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y)))))
          (K.mul (K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y))))
            (K.mul (w z) (K.mul (V (b t x) (b (t + 1) z)) (pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y)))))
        generalize gp K w V l ex k (t + 1) n z y = m at i p2 ⊢
        generalize pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y) = ma at i ⊢
        generalize pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y) = mb at i ⊢
        generalize V (a t x) (a (t + 1) z) = va at s p1 ⊢
        generalize V (b t x) (b (t + 1) z) = vb at s p1 ⊢
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w z)) (nn_add K O _ _ (O.mul_nonneg _ _ p1 (to_sub K O _ _ i)) (O.mul_nonneg _ _ (to_sub K O _ _ s) p2))) ?_
        generalize g K V ex k t x z = v
        generalize w z = u
        lib_ring) l
    rw [K.one_mul] at c
    exact c

include w0 V0 e0 in
/-- **Jensen along the path** -/
theorem tangent (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) : ∀ n t x y m,
    O.le (K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (pow K w V l n x y)) (K.neg (kp K w V l k t n x y)))) (gp K w V l ex k t n x y)
  | 0, t, x, y, m => by
    -- ex(−k) = ex(−m) ex(m − k) and 1 + m − k ≤ ex(m − k)
    have e0' : O.le K.zero (ex (K.neg m)) := e0 (K.neg m)
    have s : ex (K.neg (k t x y)) = K.mul (ex (K.neg m)) (ex (K.add m (K.neg (k t x y)))) := by
      rw [← E.ad]
      exact congrArg ex (by lib_ring)
    show O.le (K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (V x y)) (K.neg (K.mul (k t x y) (V x y))))) (K.mul (ex (K.neg (k t x y))) (V x y))
    rw [s]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ e0' (V0 x y)) (to_sub K O _ _ (tan (K.add m (K.neg (k t x y)))))) ?_
    generalize ex (K.neg m) = p
    generalize ex (K.add m (K.neg (k t x y))) = q
    lib_ring
  | n + 1, t, x, y, m => by
    have r := sm_mo K O (fun z => K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (K.mul (w z) (K.mul (V x z) (pow K w V l n z y))))
        (K.mul (K.neg K.one) (K.mul (w z) (K.mul (V x z) (K.add (K.mul (k t x z) (pow K w V l n z y)) (kp K w V l k (t + 1) n z y))))))) 
      (fun z => K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y))) l (fun z _ => by
        have i := tangent E tan n (t + 1) z y (K.add m (K.neg (k t x z)))
        have s : ex (K.neg m) = K.mul (ex (K.neg (k t x z))) (ex (K.neg (K.add m (K.neg (k t x z))))) := by
          rw [← E.ad]
          exact congrArg ex (by lib_ring)
        rw [s]
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (e0 (K.neg (k t x z))) (V0 x z))) (to_sub K O _ _ i)) ?_
        unfold g
        generalize ex (K.neg (k t x z)) = p
        generalize ex (K.neg (K.add m (K.neg (k t x z)))) = q
        generalize gp K w V l ex k (t + 1) n z y = u
        generalize kp K w V l k (t + 1) n z y = v
        generalize pow K w V l n z y = f
        lib_ring)
    rw [sm_sc, sm_ad, sm_sc, sm_sc] at r
    have j : K.add (K.mul (K.add K.one m) (pow K w V l (n + 1) x y)) (K.neg (kp K w V l k t (n + 1) x y)) =
        K.add (K.mul (K.add K.one m) (pow K w V l (n + 1) x y)) (K.mul (K.neg K.one) (kp K w V l k t (n + 1) x y)) := by
      generalize pow K w V l (n + 1) x y = f
      generalize kp K w V l k t (n + 1) x y = v
      lib_ring
    rw [j]
    exact r

include w0 V0 e0 in
/-- **moving a path: only the mean cost enters** -/
theorem mean (rt : Rt K O) (h1 : O.le K.zero K.one) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (a b : Nat → A → A)
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (b t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (K.mul (g K V ex k t x y) (g K V ex k t x y)) (K.mul (V (a t x) (a (t + 1) y)) (V (b t x) (b (t + 1) y))))
    (n t : Nat) (x y : A) (m : R) (hm : O.le (kp K w V l k t n x y) (K.mul m (pow K w V l n x y))) :
    O.le (K.mul (K.mul (ex (K.neg m)) (ex (K.neg m))) (K.mul (pow K w V l n x y) (pow K w V l n x y)))
      (K.mul (pow K w V l n (a t x) (a (t + n + 1) y)) (pow K w V l n (b t x) (b (t + n + 1) y))) := by
  have P := O.mul_nonneg _ _ (e0 (K.neg m)) (pow_nn K O w V l w0 V0 n x y)
  have T : O.le (K.mul (ex (K.neg m)) (pow K w V l n x y)) (gp K w V l ex k t n x y) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (tangent K O w V l ex k w0 V0 e0 E tan n t x y m)) (O.mul_nonneg _ _ (e0 (K.neg m)) (to_sub K O _ _ hm))) ?_
    generalize ex (K.neg m) = p
    generalize gp K w V l ex k t n x y = u
    generalize kp K w V l k t n x y = v
    generalize pow K w V l n x y = f
    lib_ring
  have S := PlaqMove.mul_sq K O _ _ _ _ P (gp_nn K O w V l ex k w0 V0 e0 n t x y) T T
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ S) ?_) (sq K O w V l ex k w0 V0 e0 rt h1 a b ia ib h n t x y)
  generalize ex (K.neg m) = p
  generalize gp K w V l ex k t n x y = u
  generalize pow K w V l n x y = f
  lib_ring

end

end PathMean

#print axioms PathMean.sq
#print axioms PathMean.tangent
#print axioms PathMean.mean
