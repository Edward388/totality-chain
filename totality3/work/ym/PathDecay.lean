/-
  ym/PathDecay — T45, CL1-b3 (Band0, region of BandP, step 47m-11g): the size of the classical path of ym/ClassPath and of its last momentum.
  h solves the classical equation for the forms T, M and h_(n+1) = 0.  a_t = T(h_t, h_t).
    conv     a_t + a_(t+2) ≥ (2 + 4 m) a_(t+1) if M ≥ m T at h_(t+1)
    down     **so (1 + 4 m) a_(t+1) ≤ a_t**, read from the end
    decay    **(1 + 4 m)^t a_t ≤ a_0**
    flat     **in a direction e with M(·, e) = 0 the path is linear: T(h_t, e) = s T(h_n, e) for t + s = n + 1**, so T(δ, e) = (n + 1) T(h_n, e)
    last     **the last momentum is P_(n+1)(w) = 2 T(h_n, w)**
  So the exchange of ym/FormSwap leaves a term which is exponentially small for the massive directions and 1 / (n + 1) for the flat ones.
  An ordered commutative ring, no eigenvalues.  Lean 4 core only, no axioms.
-/
import ym.ClassPath

namespace PathDecay

open YMChain UVRec
open FormSwap (Bi El P mom tw)
open ClassPath (Lb)
open SU2Char (cN)
open QuadSwap (sb)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {X : Type} (ad : X → X → X) (ng : X → X) (sc : R → X → X) (ze : X)
variable (T M : X → X → R) (bT : Lb K ad ng sc ze T) (bM : Lb K ad ng sc ze M) (T0 : ∀ x, O.le K.zero (T x x)) (h : Nat → X) (E : El K ad ng T M h)

include bT E in
/-- the equation against v -/
theorem el_v (t : Nat) (v : X) : K.add (T (h t) v) (T (h (t + 2)) v) = K.add (tw K (T (h (t + 1)) v)) (tw K (M (h (t + 1)) v)) := by
  have e := E t v
  rw [bT.bi.al, bT.bi.al, bT.bi.nl, bT.bi.nl] at e
  generalize T (h t) v = x1 at e ⊢
  generalize T (h (t + 2)) v = x2 at e ⊢
  generalize T (h (t + 1)) v = x3 at e ⊢
  generalize M (h (t + 1)) v = x4 at e ⊢
  refine Eq.trans (b := K.add (K.add (tw K x3) (tw K x4)) (K.neg (K.add (K.add (K.add x3 (K.neg x2)) (K.neg (K.add x1 (K.neg x3)))) (tw K x4)))) ?_ ?_
  · unfold tw
    lib_ring
  · rw [e]
    lib_ring

include bT T0 in
/-- twice the product -/
theorem am (x y : X) : O.le (tw K (T x y)) (K.add (T x x) (T y y)) := by
  refine of_cert K O _ _ _ (T0 (ad x (ng y))) ?_
  rw [bT.bi.ar, bT.bi.al, bT.bi.al, bT.bi.nr, bT.bi.nl, bT.bi.nr, bT.bi.nl, bT.bi.sy y x]
  unfold tw
  generalize T x x = x1
  generalize T x y = x2
  generalize T y y = x3
  lib_ring

/-- 1 + 4 m -/
def g4 (m : R) : R := K.add K.one (K.add (tw K m) (tw K m))

include bT T0 E in
/-- **the squares are convex** -/
theorem conv (m : R) (t : Nat) (hm : O.le (K.mul m (T (h (t + 1)) (h (t + 1)))) (M (h (t + 1)) (h (t + 1)))) :
    O.le (K.add (T (h (t + 1)) (h (t + 1))) (K.mul (g4 K m) (T (h (t + 1)) (h (t + 1))))) (K.add (T (h t) (h t)) (T (h (t + 2)) (h (t + 2)))) := by
  have e := el_v K ad ng sc ze T M bT h E t (h (t + 1))
  have a := to_sub K O _ _ (am K O ad ng sc ze T bT T0 (h t) (h (t + 1)))
  have b := to_sub K O _ _ (am K O ad ng sc ze T bT T0 (h (t + 2)) (h (t + 1)))
  have c := to_sub K O _ _ hm
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a b) (nn_add K O _ _ (nn_add K O _ _ c c) (nn_add K O _ _ c c))) ?_
  generalize T (h t) (h (t + 1)) = x1 at e ⊢
  generalize T (h (t + 2)) (h (t + 1)) = x2 at e ⊢
  generalize T (h (t + 1)) (h (t + 1)) = x3 at e ⊢
  generalize M (h (t + 1)) (h (t + 1)) = x4 at e ⊢
  generalize T (h t) (h t) = x5
  generalize T (h (t + 2)) (h (t + 2)) = x6
  have e1 : x1 = K.add (K.add (tw K x3) (tw K x4)) (K.neg x2) := by
    rw [← e]
    lib_ring
  rw [e1]
  unfold g4 tw
  lib_ring

variable (n : Nat) (hT : h (n + 1) = ze)

include bT T0 E hT in
/-- **down, read from the end** -/
theorem down (m : R) (m0 : O.le K.zero m) (hm : ∀ t s, t + s = n + 1 → O.le (K.mul m (T (h t) (h t))) (M (h t) (h t))) :
    ∀ s t, t + s = n → O.le (K.mul (g4 K m) (T (h (t + 1)) (h (t + 1)))) (T (h t) (h t))
  | 0, t, e => by
    have e' : t = n := e
    rw [e', hT, bT.zr]
    exact of_cert K O _ _ _ (T0 (h n)) (by lib_ring)
  | s + 1, t, e => by
    have i := down m m0 hm s (t + 1) (by rw [← e]; lib_nat)
    have c := conv K O ad ng sc ze T M bT T0 h E m t (hm (t + 1) (s + 1) (by rw [← e]; lib_nat))
    have p := O.mul_nonneg _ _ m0 (T0 (h (t + 1 + 1)))
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ i) (to_sub K O _ _ c)) (nn_add K O _ _ (nn_add K O _ _ p p) (nn_add K O _ _ p p))) ?_
    show K.add (T (h t) (h t)) (K.neg (K.mul (g4 K m) (T (h (t + 1)) (h (t + 1))))) =
      K.add (K.add (K.add (T (h (t + 1)) (h (t + 1))) (K.neg (K.mul (g4 K m) (T (h (t + 2)) (h (t + 2)))))) (K.add (K.add (T (h t) (h t)) (T (h (t + 2)) (h (t + 2))))
        (K.neg (K.add (T (h (t + 1)) (h (t + 1))) (K.mul (g4 K m) (T (h (t + 1)) (h (t + 1)))))))) (K.add (K.add (K.mul m (T (h (t + 2)) (h (t + 2)))) (K.mul m (T (h (t + 2)) (h (t + 2)))))
        (K.add (K.mul m (T (h (t + 2)) (h (t + 2)))) (K.mul m (T (h (t + 2)) (h (t + 2))))))
    generalize T (h (t + 2)) (h (t + 2)) = x1
    generalize T (h (t + 1)) (h (t + 1)) = x2
    generalize T (h t) (h t) = x3
    unfold g4 tw
    lib_ring

include bT T0 E hT in
/-- **the decay** -/
theorem decay (h1 : O.le K.zero K.one) (m : R) (m0 : O.le K.zero m) (hm : ∀ t s, t + s = n + 1 → O.le (K.mul m (T (h t) (h t))) (M (h t) (h t))) :
    ∀ t s, t + s = n + 1 → O.le (K.mul (MomSize.pw K (g4 K m) t) (T (h t) (h t))) (T (h 0) (h 0))
  | 0, _, _ => R2aAbs.leq K O _ _ (K.one_mul _)
  | t + 1, s, e => by
    have g0 : O.le K.zero (g4 K m) := nn_add K O _ _ h1 (nn_add K O _ _ (nn_add K O _ _ m0 m0) (nn_add K O _ _ m0 m0))
    have p0 : ∀ k, O.le K.zero (MomSize.pw K (g4 K m) k) := fun k => by
      induction k with
      | zero => exact h1
      | succ k ih => exact O.mul_nonneg _ _ g0 ih
    have i := decay h1 m m0 hm t (s + 1) (by rw [← e]; lib_nat)
    have d := down K O ad ng sc ze T M bT T0 h E n hT m m0 hm s t (Nat.succ.inj ((show t + s + 1 = t + 1 + s by lib_nat).trans e))
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (p0 t) (to_sub K O _ _ d)) ?_) i
    show K.add (K.mul (MomSize.pw K (g4 K m) t) (T (h t) (h t))) (K.neg (K.mul (K.mul (g4 K m) (MomSize.pw K (g4 K m) t)) (T (h (t + 1)) (h (t + 1))))) = _
    generalize T (h (t + 1)) (h (t + 1)) = x2
    generalize T (h t) (h t) = x3
    generalize MomSize.pw K (g4 K m) t = x4
    generalize g4 K m = x5
    lib_ring

include bT E hT in
/-- **a flat direction** -/
theorem flat (e : X) (he : ∀ x, M x e = K.zero) : ∀ s t, t + s = n + 1 → T (h t) e = K.mul (cN K s) (T (h n) e)
  | 0, t, q => by
    have q' : t = n + 1 := q
    rw [q', hT, bT.bi.sy, bT.zr]
    show K.zero = K.mul K.zero (T (h n) e)
    lib_ring
  | 1, t, q => by
    have q' : t = n := Nat.succ.inj q
    rw [q']
    show T (h n) e = K.mul (K.add K.one K.zero) (T (h n) e)
    lib_ring
  | s + 2, t, q => by
    have a := flat e he (s + 1) (t + 1) (by rw [← q]; lib_nat)
    have b := flat e he s (t + 2) (by rw [← q]; lib_nat)
    have c := el_v K ad ng sc ze T M bT h E t e
    rw [he, a, b] at c
    generalize T (h n) e = y at c ⊢
    generalize T (h t) e = x at c ⊢
    refine Eq.trans (b := K.add (K.add x (K.mul (cN K s) y)) (K.neg (K.mul (cN K s) y))) (by lib_ring) ?_
    rw [c]
    show K.add (K.add (tw K (K.mul (K.add K.one (cN K s)) y)) (tw K K.zero)) (K.neg (K.mul (cN K s) y)) = K.mul (K.add K.one (K.add K.one (cN K s))) y
    generalize cN K s = z
    unfold tw
    lib_ring

include bT bM E hT in
/-- **the last momentum** -/
theorem last (w : X) : P K ad ng T M h (n + 1) w = tw K (T (h n) w) := by
  rw [mom K ad ng T M h E n w, hT, bT.bi.al, bT.bi.nl, bT.bi.sy ze w, bT.zr, bM.bi.sy ze w, bM.zr]
  unfold tw
  generalize T (h n) w = x
  lib_ring

end PathDecay
#print axioms PathDecay.el_v
#print axioms PathDecay.am
#print axioms PathDecay.conv
#print axioms PathDecay.down
#print axioms PathDecay.decay
#print axioms PathDecay.flat
#print axioms PathDecay.last
