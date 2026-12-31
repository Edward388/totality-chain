/-
  ym/TwLead — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 40): the size of the terms of one site of
  ym/TwPot, gain and cost.
  g is the rate of the mass (σ for a small mass σ²), u = 1/g, h = 1/(1 + g), t = h' − h the change, δ the lowering, D = t − 3 δ, 0 ≤ g ≤ M, k = M + 3.
    ww       u ≤ 2 w for w = h/(1 − h²)
    vv       2 v ≤ u + 2 + g for v = 1/(1 − h²)
    QQ       (1 + h h') v v' + u'²/2 ≤ (u + k)² when u'² ≤ (1 + g) u²
    pow      g (u + k)⁴ ≤ u³ + Kc u²
    lead     **2 tm ≤ 2 w' t − 3 u' δ + (4/3)(u³ + Kc u²) t² + u'² t² + (9 u'² + 3 g u'⁴) δ²**
  So a site has the gain (3/2) δ/g, the cost (2/3) t²/g³, a term w' t of first order, and terms which are smaller by one power of g or of the second order
  in δ.  With two polarisations which pay the cost this is β = 4/3 against 2 α = 3 in ym/TwGrow.grow, once t and δ are written in the phases of the modes;
  that, the sum of the terms of first order and the smaller terms are not treated here.  Over every ordered commutative ring; the inverses are hypotheses.
  Lean 4 core only, no axioms.
-/
import ym.TwPot

namespace TwLead

open YMChain QBinom UVRec GaussLoss
open TwPot (qq Sg bb tm)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable (g h u v : R) (g0 : O.le K.zero g) (h0 : O.le K.zero h) (u0 : O.le K.zero u) (v0 : O.le K.zero v) (gh : K.mul h (K.add K.one g) = K.one) (hu : K.mul u g = K.one)
  (hv : K.mul v (K.add K.one (K.neg (K.mul h h))) = K.one)

include gh hu hv in
/-- v (2 + g) = G² u -/
theorem v_eq : K.mul v (K.add (tw K) g) = K.mul u (K.mul (K.add K.one g) (K.add K.one g)) := by
  have e : K.mul u (K.mul (K.add K.one g) (K.add K.one g)) = K.mul (K.mul v (K.add K.one (K.neg (K.mul h h)))) (K.mul u (K.mul (K.add K.one g) (K.add K.one g))) := by
    rw [hv]
    generalize K.mul (K.add K.one g) (K.add K.one g) = z
    lib_ring
  have f : K.mul (K.mul v (K.add K.one (K.neg (K.mul h h)))) (K.mul u (K.mul (K.add K.one g) (K.add K.one g))) =
      K.mul (K.mul v u) (K.add (K.mul (K.add K.one g) (K.add K.one g)) (K.neg (K.mul (K.mul h (K.add K.one g)) (K.mul h (K.add K.one g))))) := by lib_ring
  rw [e, f, gh]
  have k : K.mul (K.mul v u) (K.add (K.mul (K.add K.one g) (K.add K.one g)) (K.neg (K.mul K.one K.one))) = K.mul (K.mul u g) (K.mul v (K.add (tw K) g)) := by
    unfold tw
    lib_ring
  rw [k, hu]
  lib_ring

include g0 v0 gh hu hv in
theorem vv : O.le (K.mul (tw K) v) (K.add u (K.add (tw K) g)) := by
  have e := v_eq K g h u v gh hu hv
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ v0 g0) ?_
  have f : K.add u (K.add (tw K) g) = K.mul u (K.mul (K.add K.one g) (K.add K.one g)) := by
    have a : K.mul u (K.mul (K.add K.one g) (K.add K.one g)) = K.add u (K.mul (K.mul u g) (K.add (tw K) g)) := by
      unfold tw
      lib_ring
    rw [a, hu]
    lib_ring
  rw [f, ← e]
  lib_ring

include g0 h0 u0 gh hu hv in
theorem ww (h1 : O.le K.zero K.one) : O.le u (K.mul (tw K) (K.mul h v)) := by
  have e := v_eq K g h u v gh hu hv
  have t2 : O.le K.one (K.add (tw K) g) := of_cert K O _ _ _ (nn_add K O _ _ h1 g0) (by
    unfold tw
    lib_ring)
  refine TwistDet.can K O (K.add (tw K) g) _ _ t2 ?_
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ u0 g0) ?_
  have f : K.mul (K.add (tw K) g) (K.mul (tw K) (K.mul h v)) = K.mul (K.mul (tw K) h) (K.mul v (K.add (tw K) g)) := by lib_ring
  have k : K.mul (K.mul (tw K) h) (K.mul u (K.mul (K.add K.one g) (K.add K.one g))) = K.mul (K.mul h (K.add K.one g)) (K.mul (K.mul (tw K) u) (K.add K.one g)) := by lib_ring
  rw [f, e, k, gh]
  unfold tw
  lib_ring
end

/-- the constant of the smaller terms -/
def Kc (k M : R) : R := K.mul k (K.add (fo K) (K.add (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul k M)) (K.add (K.mul (fo K) (K.mul (K.mul k M) (K.mul k M))) (K.mul (K.mul k M) (K.mul (K.mul k M) (K.mul k M))))))

theorem pow (h1 : O.le K.zero K.one) (g u k M : R) (g0 : O.le K.zero g) (hM : O.le g M) (u0 : O.le K.zero u) (k0 : O.le K.zero k) (hu : K.mul u g = K.one) :
    O.le (K.mul g (K.mul (K.mul (K.add u k) (K.add u k)) (K.mul (K.add u k) (K.add u k)))) (K.add (K.mul u (K.mul u u)) (K.mul (Kc K k M) (K.mul u u))) := by
  have a0 := O.mul_nonneg _ _ k0 g0
  have am : O.le (K.mul k g) (K.mul k M) := of_cert K O _ _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ hM)) (by lib_ring)
  have a2 := mul2 K O _ _ _ _ a0 a0 am am
  have a3 := mul2 K O _ _ _ _ a0 (O.mul_nonneg _ _ a0 a0) am a2
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have s0 : O.le K.zero (K.mul (tw K) (K.add K.one (tw K))) := O.mul_nonneg _ _ t0 (nn_add K O _ _ h1 t0)
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 (TwistGap.sq0 K O u))
    (nn_add K O _ _ (O.mul_nonneg _ _ s0 (to_sub K O _ _ am)) (nn_add K O _ _ (O.mul_nonneg _ _ f0 (to_sub K O _ _ a2)) (to_sub K O _ _ a3)))
  refine of_cert K O _ _ _ c ?_
  have e : K.mul g (K.mul (K.mul (K.add u k) (K.add u k)) (K.mul (K.add u k) (K.add u k))) =
      K.add (K.mul (K.mul u g) (K.mul u (K.mul u u))) (K.add (K.mul (K.mul u g) (K.mul (K.mul (fo K) k) (K.mul u u)))
        (K.add (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul (K.mul k k) (K.mul g (K.mul u u))))
          (K.add (K.mul (K.mul u g) (K.mul (fo K) (K.mul k (K.mul k k)))) (K.mul g (K.mul (K.mul k k) (K.mul k k)))))) := by
    unfold fo tw
    lib_ring
  have f : K.mul (K.mul k (K.mul u u)) (K.add (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.add (K.mul k M) (K.neg (K.mul k g))))
        (K.add (K.mul (fo K) (K.add (K.mul (K.mul k M) (K.mul k M)) (K.neg (K.mul (K.mul k g) (K.mul k g)))))
          (K.add (K.mul (K.mul k M) (K.mul (K.mul k M) (K.mul k M))) (K.neg (K.mul (K.mul k g) (K.mul (K.mul k g) (K.mul k g))))))) =
      K.add (K.mul (K.mul k (K.mul u u)) (K.add (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul k M)) (K.add (K.mul (fo K) (K.mul (K.mul k M) (K.mul k M))) (K.mul (K.mul k M) (K.mul (K.mul k M) (K.mul k M))))))
        (K.neg (K.add (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul (K.mul k k) (K.mul g (K.mul u u))))
          (K.add (K.mul (K.mul (K.mul u g) (K.mul u g)) (K.mul (fo K) (K.mul k (K.mul k k)))) (K.mul (K.mul (K.mul u g) (K.mul u g)) (K.mul g (K.mul (K.mul k k) (K.mul k k))))))) := by
    generalize fo K = f
    generalize K.mul (tw K) (K.add K.one (tw K)) = s
    lib_ring
  rw [e, f, hu]
  unfold Kc
  generalize fo K = f
  generalize K.mul (tw K) (K.add K.one (tw K)) = s
  lib_ring

section
variable (g g' h h' u u' v v' k M s : R) (h1 : O.le K.zero K.one) (g0 : O.le K.zero g) (g0' : O.le K.zero g') (hM : O.le g M) (hM' : O.le g' M)
  (h0 : O.le K.zero h) (h0' : O.le K.zero h') (u0 : O.le K.zero u) (u0' : O.le K.zero u') (v0 : O.le K.zero v) (v0' : O.le K.zero v')
  (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one) (hu : K.mul u g = K.one) (hu' : K.mul u' g' = K.one)
  (hv : K.mul v (K.add K.one (K.neg (K.mul h h))) = K.one) (hv' : K.mul v' (K.add K.one (K.neg (K.mul h' h'))) = K.one)
  (slow : O.le (K.mul u' u') (K.mul (K.add K.one g) (K.mul u u))) (hs : K.mul (fo K) s = K.one) (hk : k = K.add M (K.add K.one (tw K)))

include g0 h0 gh in
theorem h_le : O.le h K.one := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 g0) ?_
  rw [← gh]
  lib_ring

include h1 g0 g0' hM hM' h0 h0' u0 u0' v0 v0' gh gh' hu hu' hv hv' slow hs hk in
/-- **the factor of the change** -/
theorem QQ : O.le (K.add (K.mul (K.add K.one (K.mul h h')) (K.mul v v')) (K.mul (tw K) (K.mul s (K.mul u' u')))) (K.mul (K.add u k) (K.add u k)) := by
  have t0 := nn_add K O _ _ h1 h1
  have M0 := O.le_trans _ _ _ g0 hM
  have u1 : O.le u' (K.add u K.one) := by
    refine TwLog.root K O _ _ h1 (of_cert K O _ _ _ u0 (by lib_ring)) ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ slow) (nn_add K O _ _ u0 h1)) ?_
    have e : K.mul (K.add K.one g) (K.mul u u) = K.add (K.mul u u) (K.mul (K.mul u g) u) := by lib_ring
    rw [e, hu]
    lib_ring
  have a := vv K O g h u v g0 v0 gh hu hv
  have b := vv K O g' h' u' v' g0' v0' gh' hu' hv'
  have c1 : O.le (K.mul (tw K) v) (K.add u (K.add (tw K) M)) := of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ hM)) (by
    generalize tw K = t
    lib_ring)
  have c2 : O.le (K.mul (tw K) v') (K.add (K.add u K.one) (K.add (tw K) M)) := of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ b) (to_sub K O _ _ hM')) (to_sub K O _ _ u1)) (by
    generalize tw K = t
    lib_ring)
  have p := mul2 K O _ _ _ _ (O.mul_nonneg _ _ t0 v0) (O.mul_nonneg _ _ t0 v0') c1 c2
  have hh := mul2 K O _ _ _ _ h0 h0' (h_le K O g h g0 h0 gh) (h_le K O g' h' g0' h0' gh')
  have q := mul2 K O _ _ _ _ u0' u0' u1 u1
  have f0 := nn_add K O _ _ t0 t0
  have f1 : O.le K.one (fo K) := of_cert K O _ _ _ (nn_add K O _ _ h1 t0) (by
    unfold fo tw
    lib_ring)
  refine TwistDet.can K O (fo K) _ _ f1 ?_
  have uM := nn_add K O _ _ u0 M0
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ t0 (to_sub K O _ _ p)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ v0 v0')) (to_sub K O _ _ hh)))
    (nn_add K O _ _ (O.mul_nonneg _ _ t0 (to_sub K O _ _ q))
      (nn_add K O _ _ (O.mul_nonneg _ _ t0 (nn_add K O _ _ uM (nn_add K O _ _ h1 (nn_add K O _ _ h1 h1))))
        (O.mul_nonneg _ _ t0 (nn_add K O _ _ (O.mul_nonneg _ _ M0 (nn_add K O _ _ u0 (nn_add K O _ _ uM f0)))
          (nn_add K O _ _ (nn_add K O _ _ uM uM) (nn_add K O _ _ (nn_add K O _ _ u0 u0) (nn_add K O _ _ f0 f0)))))))) ?_
  have e : K.mul (fo K) (K.add (K.mul (K.add K.one (K.mul h h')) (K.mul v v')) (K.mul (tw K) (K.mul s (K.mul u' u')))) =
      K.add (K.mul (fo K) (K.mul (K.add K.one (K.mul h h')) (K.mul v v'))) (K.mul (K.mul (fo K) s) (K.mul (tw K) (K.mul u' u'))) := by
    generalize fo K = f
    generalize tw K = t
    lib_ring
  rw [e, hs, hk]
  unfold fo tw
  lib_ring

variable (w' δ T : R) (d0 : O.le K.zero δ) (T0 : O.le K.zero T) (hT : K.mul (K.add K.one (tw K)) T = K.one) (hw' : w' = K.mul h' v')

/-- the terms of one site with the numbers of that site -/
def tms : R := K.add (K.add (K.mul w' (K.add (K.add h' (K.neg h)) (K.neg (K.mul (K.add K.one (tw K)) δ))))
    (K.mul (K.mul s (K.mul u' u')) (K.mul (K.add (K.add h' (K.neg h)) (K.neg (K.mul (K.add K.one (tw K)) δ))) (K.add (K.add h' (K.neg h)) (K.neg (K.mul (K.add K.one (tw K)) δ))))))
  (K.mul (K.mul (K.mul T g) (K.mul (K.add K.one g) (K.mul (K.add K.one g) (K.add K.one g))))
    (K.mul (K.mul (K.mul h h) (K.add (K.mul (K.mul (K.add h' (K.neg h)) (K.add K.one (K.mul h h'))) (K.mul v v')) (K.mul (tw K) (K.mul (K.mul s (K.mul u' u')) (K.add (K.add h' (K.neg h)) (K.neg (K.mul (K.add K.one (tw K)) δ)))))))
      (K.mul (K.mul h h) (K.add (K.mul (K.mul (K.add h' (K.neg h)) (K.add K.one (K.mul h h'))) (K.mul v v')) (K.mul (tw K) (K.mul (K.mul s (K.mul u' u')) (K.add (K.add h' (K.neg h)) (K.neg (K.mul (K.add K.one (tw K)) δ)))))))))

include h1 g0 g0' hM hM' h0 h0' u0 u0' v0 v0' gh gh' hu hu' hv hv' slow hs hk d0 T0 hT hw' in
/-- **gain and cost of one site** -/
theorem lead : O.le (K.mul (tw K) (tms K g h h' u' v v' s w' δ T))
    (K.add (K.add (K.mul (tw K) (K.mul w' (K.add h' (K.neg h)))) (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ))))
      (K.add (K.mul (K.add (K.mul (K.mul (fo K) T) (K.add (K.mul u (K.mul u u)) (K.mul (Kc K k M) (K.mul u u)))) (K.mul u' u')) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))
        (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul u' u')) (K.mul (K.add K.one (tw K)) (K.mul g (K.mul (K.mul u' u') (K.mul u' u'))))) (K.mul δ δ)))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have t3 : O.le K.zero (K.add K.one (tw K)) := nn_add K O _ _ h1 t0
  have M0 := O.le_trans _ _ _ g0 hM
  have k0 : O.le K.zero k := by
    rw [hk]
    exact nn_add K O _ _ M0 t3
  have s0 : O.le K.zero s := by
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ f0 (TwistGap.sq0 K O s)) (R2aAbs.leq K O _ _ ?_)
    have e : K.mul (fo K) (K.mul s s) = K.mul (K.mul (fo K) s) s := by lib_ring
    rw [e, hs]
    lib_ring
  have q1 := QQ K O g g' h h' u u' v v' k M s h1 g0 g0' hM hM' h0 h0' u0 u0' v0 v0' gh gh' hu hu' hv hv' slow hs hk
  have Q0 : O.le K.zero (K.add (K.mul (K.add K.one (K.mul h h')) (K.mul v v')) (K.mul (tw K) (K.mul s (K.mul u' u')))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 (O.mul_nonneg _ _ h0 h0')) (O.mul_nonneg _ _ v0 v0')) (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ s0 (O.mul_nonneg _ _ u0' u0')))
  have q2 := mul2 K O _ _ _ _ Q0 Q0 q1 q1
  have q3 := pow K O h1 g u k M g0 hM u0 k0 hu
  have wg := ww K O g' h' u' v' g0' h0' u0' gh' hu' hv' h1
  rw [← hw'] at wg
  have hl := h_le K O g h g0 h0 gh
  unfold tms
  have r1 : ∀ (d P q : R), K.mul (K.mul (K.mul T g) (K.mul (K.add K.one g) (K.mul (K.add K.one g) (K.add K.one g))))
      (K.mul (K.mul (K.mul h h) (K.add (K.mul (K.mul d (K.add K.one (K.mul h h'))) P) (K.mul (tw K) (K.mul q (K.add d (K.neg (K.mul (K.add K.one (tw K)) δ)))))))
        (K.mul (K.mul h h) (K.add (K.mul (K.mul d (K.add K.one (K.mul h h'))) P) (K.mul (tw K) (K.mul q (K.add d (K.neg (K.mul (K.add K.one (tw K)) δ)))))))) =
      K.mul (K.mul T (K.mul g h)) (K.mul (K.add (K.mul d (K.add (K.mul (K.add K.one (K.mul h h')) P) (K.mul (tw K) q))) (K.neg (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul q δ))))
        (K.add (K.mul d (K.add (K.mul (K.add K.one (K.mul h h')) P) (K.mul (tw K) q))) (K.neg (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul q δ))))) := fun d P q => by
    have e : ∀ X : R, K.mul (K.mul (K.mul T g) (K.mul (K.add K.one g) (K.mul (K.add K.one g) (K.add K.one g)))) (K.mul (K.mul (K.mul h h) X) (K.mul (K.mul h h) X)) =
        K.mul (K.mul (K.mul T (K.mul g h)) (K.mul X X)) (K.mul (K.mul h (K.add K.one g)) (K.mul (K.mul h (K.add K.one g)) (K.mul h (K.add K.one g)))) := fun X => by
      generalize K.add K.one g = G
      lib_ring
    rw [e, gh]
    generalize K.mul h h' = z
    generalize tw K = t
    lib_ring
  rw [r1]
  have r2 : K.mul u' u' = K.mul (fo K) (K.mul s (K.mul u' u')) := by
    have e : K.mul (fo K) (K.mul s (K.mul u' u')) = K.mul (K.mul (fo K) s) (K.mul u' u') := by lib_ring
    rw [e, hs]
    lib_ring
  have r3 : ∀ z : R, K.mul (K.add K.one (tw K)) z = K.mul (K.mul (K.mul (K.add K.one (tw K)) T) (K.add K.one (tw K))) z := fun z => by
    rw [hT]
    lib_ring
  have m1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ t3 d0) (to_sub K O _ _ wg)
  have m4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 T0) (TwistGap.sq0 K O (K.add h' (K.neg h)))) (nn_add K O _ _ (to_sub K O _ _ q3) (O.mul_nonneg _ _ g0 (to_sub K O _ _ q2)))
  have q00 := O.mul_nonneg _ _ s0 (O.mul_nonneg _ _ u0' u0')
  rw [r3 (K.mul g (K.mul (K.mul u' u') (K.mul u' u')))]
  revert r2 m1 m4 q00
  generalize K.add (K.mul u (K.mul u u)) (K.mul (Kc K k M) (K.mul u u)) = V
  generalize K.mul (K.mul (K.add u k) (K.add u k)) (K.mul (K.add u k) (K.add u k)) = V'
  generalize K.mul (K.add K.one (K.mul h h')) (K.mul v v') = P
  generalize K.mul s (K.mul u' u') = q
  generalize K.add h' (K.neg h) = d
  intro r2 m1 m4 q00
  rw [r2]
  have m2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 q00) (TwistGap.sq0 K O (K.add d (K.mul (K.add K.one (tw K)) δ)))
  have m3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ T0 g0)) (nn_add K O _ _
    (O.mul_nonneg _ _ (to_sub K O _ _ hl) (TwistGap.sq0 K O (K.add (K.mul d (K.add P (K.mul (tw K) q))) (K.neg (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul q δ))))))
    (TwistGap.sq0 K O (K.add (K.mul d (K.add P (K.mul (tw K) q))) (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.mul q δ)))))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ m1 m2) (nn_add K O _ _ m3 m4)) ?_
  unfold fo tw
  lib_ring
end

/-- the terms are those of ym/TwPot -/
theorem same (g h u v w D : Nat → R) (T s δ : R) (n : Nat) (hD : D n = K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) δ))) :
    tm K g h u v w D T s n = tms K (g n) (h n) (h (n + 1)) (u (n + 1)) (v n) (v (n + 1)) s (w (n + 1)) δ T := by
  unfold tm Sg bb qq tms
  rw [hD]

end TwLead
#print axioms TwLead.v_eq
#print axioms TwLead.vv
#print axioms TwLead.ww
#print axioms TwLead.pow
#print axioms TwLead.h_le
#print axioms TwLead.QQ
#print axioms TwLead.lead
#print axioms TwLead.same
