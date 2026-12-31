/-
  ym/TwRest — T45, CL1-b3 (Band, large boxes, step 47m-16l): **the size of the terms of second order at one site**.
  a, a + e are the numbers of the mode at neighbouring sites, E = |e|², q = (2 − ρ)², G a bound of 1 + g at both sites, u'² ≤ (1 + g) u².
    um       u² |a|² ≤ 1
    tsize    **q t² ≤ 8 E + 2 u² E²**, t = h' − h
    dsq      **δ² ≤ (G² u² E)²** for the lowering δ of ym/TwSums
    ersize   **q er ≤ (8 Kc + 6 G) u² (8 E + 2 u² E²) + 3 q (9 G u² + 3 G² u³) (G² u² E)²**, er the terms of ym/TwSums.sums
  So er is at most a constant times u² E + (u⁴ + u⁶ + u⁷) E², while the balance of ym/TwAng has the size u⁵ |a|² E, about u³ E.  That the sum over the
  modes of the first is therefore smaller by the logarithm and by powers is a count by hand and is not proved here.
  Over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwSums

namespace TwRest

open YMChain QBinom UVRec
open GaussLoss hiding dt
open TwAng (ip sq3)
open TwGroup (mul2)
open TwSite (qr ei th)
open TwPola (xx)
open TwLead (Kc)
open TwSums (er)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem um (g u m : R) (g0 : O.le K.zero g) (u0 : O.le K.zero u) (m0 : O.le K.zero m) (hm : K.mul g g = K.mul (K.add K.one g) m) (hu : K.mul u g = K.one) :
    O.le (K.mul (K.mul u u) m) K.one := by
  have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (O.mul_nonneg _ _ g0 m0)
  have e : K.one = K.mul (K.mul u u) (K.mul (K.add K.one g) m) := by
    rw [← hm]
    have f : K.mul (K.mul u u) (K.mul g g) = K.mul (K.mul u g) (K.mul u g) := by lib_ring
    rw [f, hu, K.one_mul]
  refine O.le_trans _ _ _ ?_ (R2aAbs.leq K O _ _ e.symm)
  refine of_cert K O _ _ _ p ?_
  lib_ring

/-- the change of the mass -/
theorem ipb (a1 a2 a3 e1 e2 e3 : R) : O.le (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3))
    (K.add (K.mul (ei K) (K.mul (sq3 K a1 a2 a3) (sq3 K e1 e2 e3))) (K.mul (tw K) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))) := by
  have c := TwOrb.cs K O e1 e2 e3 a1 a2 a3
  have c2 := nn_add K O _ _ c c
  have c4 := nn_add K O _ _ c2 c2
  have s := TwistGap.sq0 K O (K.add (K.mul (tw K) (TwPola.dt K a1 a2 a3 e1 e2 e3)) (K.neg (sq3 K e1 e2 e3)))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ c4 c4) s) ?_
  have x : ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3) =
      K.mul (K.add (K.mul (tw K) (TwPola.dt K a1 a2 a3 e1 e2 e3)) (sq3 K e1 e2 e3)) (K.add (K.mul (tw K) (TwPola.dt K a1 a2 a3 e1 e2 e3)) (sq3 K e1 e2 e3)) := by
    unfold ip sq3 TwPola.dt
    generalize tw K = t
    lib_ring
  have y : ip K e1 e2 e3 a1 a2 a3 = K.mul (TwPola.dt K a1 a2 a3 e1 e2 e3) (TwPola.dt K a1 a2 a3 e1 e2 e3) := by
    unfold ip TwPola.dt
    lib_ring
  rw [x, y]
  generalize TwPola.dt K a1 a2 a3 e1 e2 e3 = z
  generalize sq3 K a1 a2 a3 = m
  generalize sq3 K e1 e2 e3 = E
  unfold ei fo tw
  lib_ring

/-- **the change of the inverse rate** -/
theorem tsize (h1 : O.le K.zero K.one) (g g' h h' u ρ a1 a2 a3 e1 e2 e3 : R) (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one)
    (hm : K.add (K.add K.one g) h = K.add (tw K) (sq3 K a1 a2 a3)) (hm' : K.add (K.add K.one g') h' = K.add (tw K) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)))
    (g0 : O.le K.zero g) (g0' : O.le K.zero g') (u0 : O.le K.zero u) (hu : K.mul u g = K.one) (r1 : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g') :
    O.le (K.mul (qr K ρ) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))
      (K.add (K.mul (ei K) (sq3 K e1 e2 e3)) (K.mul (tw K) (K.mul (K.mul u u) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3))))) := by
  have s := TwPhas.site K O h1 g g' h h' u ρ a1 a2 a3 e1 e2 e3 gh gh' hm hm' g0 g0' hu r1 hr
  refine O.le_trans _ _ _ s ?_
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have m0 : O.le K.zero (sq3 K a1 a2 a3) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have b := um K O g u _ g0 u0 m0 (TwPhas.mass K g h _ gh hm) hu
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have c0 : O.le K.zero (ei K) := O.mul_nonneg _ _ t0 (nn_add K O _ _ t0 t0)
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (to_sub K O _ _ (ipb K O a1 a2 a3 e1 e2 e3))
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 E0) (to_sub K O _ _ b)
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
  generalize ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3) = x
  generalize sq3 K a1 a2 a3 = m
  generalize sq3 K e1 e2 e3 = E
  generalize ei K = c8
  generalize tw K = c2
  lib_ring

/-- **the square of the lowering** -/
theorem dsq (g g' u u' w w' G a1 a2 a3 e1 e2 e3 : R) (w0 : O.le K.zero w) (w0' : O.le K.zero w') (hw : K.mul (sq3 K a1 a2 a3) w = K.one) (G0 : O.le K.zero G)
    (hw2 : w' = K.mul (K.add K.one g') (K.mul u' u')) (hG' : O.le (K.add K.one g') G) (hU : O.le (K.mul u' u') (K.mul G (K.mul u u))) :
    O.le (K.mul (K.mul (K.mul w w') (xx K a1 a2 a3 e1 e2 e3)) (K.mul (K.mul w w') (xx K a1 a2 a3 e1 e2 e3)))
      (K.mul (K.mul (K.mul G G) (K.mul (K.mul u u) (sq3 K e1 e2 e3))) (K.mul (K.mul G G) (K.mul (K.mul u u) (sq3 K e1 e2 e3)))) := by
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have d0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 w0') (TwOrb.cs K O e1 e2 e3 a1 a2 a3)
  have a := TwSums.dsize K O a1 a2 a3 e1 e2 e3 w w' w0 w0' hw
  have b : O.le (K.mul w' (sq3 K e1 e2 e3)) (K.mul (K.mul G G) (K.mul (K.mul u u) (sq3 K e1 e2 e3))) := by
    have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hG') (TwistGap.sq0 K O u')) E0
    have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ G0 (to_sub K O _ _ hU)) E0
    rw [hw2]
    refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
    generalize sq3 K e1 e2 e3 = E
    lib_ring
  have c := O.le_trans _ _ _ a b
  exact mul2 K O _ _ _ _ d0 d0 c c

theorem kc0 (h1 : O.le K.zero K.one) (k M : R) (k0 : O.le K.zero k) (M0 : O.le K.zero M) : O.le K.zero (Kc K k M) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have x := O.mul_nonneg _ _ k0 M0
  exact O.mul_nonneg _ _ k0 (nn_add K O _ _ f0 (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 (nn_add K O _ _ h1 t0)) x)
    (nn_add K O _ _ (O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ x x)) (O.mul_nonneg _ _ x (O.mul_nonneg _ _ x x)))))

/-- **the terms of second order** -/
theorem ersize (h1 : O.le K.zero K.one) (h g u δ : Nat → R) (k M q G r D : R) (n : Nat) (k0 : O.le K.zero k) (M0 : O.le K.zero M) (q0 : O.le K.zero q)
    (g0 : O.le K.zero (g n)) (hu : K.mul (u n) (g n) = K.one)
    (hU : O.le (K.mul (u (n + 1)) (u (n + 1))) (K.mul G (K.mul (u n) (u n))))
    (ht : O.le (K.mul q (K.mul (K.add (h (n + 1)) (K.neg (h n))) (K.add (h (n + 1)) (K.neg (h n))))) r) (hd : O.le (K.mul (δ n) (δ n)) D) :
    O.le (K.mul q (er K h g u δ k M n))
      (K.add (K.mul (K.mul (K.add (K.mul (ei K) (Kc K k M)) (K.mul (K.mul (tw K) (th K)) G)) (K.mul (u n) (u n))) r)
        (K.mul q (K.mul (K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul G (K.mul (u n) (u n)))) (K.mul (th K) (K.mul (K.mul G G) (K.mul (u n) (K.mul (u n) (u n))))))) D))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have r0 : O.le K.zero (th K) := nn_add K O _ _ h1 t0
  have e0 : O.le K.zero (ei K) := O.mul_nonneg _ _ t0 (nn_add K O _ _ t0 t0)
  have c0 := kc0 K O h1 k M k0 M0
  have v0 := TwistGap.sq0 K O (u (n + 1))
  have U0 := TwistGap.sq0 K O (u n)
  have a1 : O.le (K.add (K.mul (ei K) (K.mul (Kc K k M) (K.mul (u n) (u n)))) (K.mul (K.mul (tw K) (th K)) (K.mul (u (n + 1)) (u (n + 1)))))
      (K.mul (K.add (K.mul (ei K) (Kc K k M)) (K.mul (K.mul (tw K) (th K)) G)) (K.mul (u n) (u n))) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 r0) (to_sub K O _ _ hU)) ?_
    generalize Kc K k M = c
    generalize ei K = c8
    generalize th K = c3
    generalize tw K = c2
    lib_ring
  have b1 := mul2 K O _ _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ e0 (O.mul_nonneg _ _ c0 U0)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 r0) v0))
    (O.mul_nonneg _ _ q0 (TwistGap.sq0 K O (K.add (h (n + 1)) (K.neg (h n))))) a1 ht
  have a2 := mul2 K O _ _ _ _ v0 v0 hU hU
  have f : K.mul (g n) (K.mul (K.mul G (K.mul (u n) (u n))) (K.mul G (K.mul (u n) (u n)))) = K.mul (K.mul G G) (K.mul (u n) (K.mul (u n) (u n))) := by
    have f1 : K.mul (g n) (K.mul (K.mul G (K.mul (u n) (u n))) (K.mul G (K.mul (u n) (u n)))) = K.mul (K.mul (u n) (g n)) (K.mul (K.mul G G) (K.mul (u n) (K.mul (u n) (u n)))) := by lib_ring
    rw [f1, hu, K.one_mul]
  have a3 : O.le (K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul (u (n + 1)) (u (n + 1)))) (K.mul (th K) (K.mul (g n) (K.mul (K.mul (u (n + 1)) (u (n + 1))) (K.mul (u (n + 1)) (u (n + 1))))))))
      (K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul G (K.mul (u n) (u n)))) (K.mul (th K) (K.mul (K.mul G G) (K.mul (u n) (K.mul (u n) (u n))))))) := by
    rw [← f]
    have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ r0 (O.mul_nonneg _ _ r0 r0)) (to_sub K O _ _ hU)
    have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ r0 r0) g0) (to_sub K O _ _ a2)
    refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
    generalize th K = c3
    lib_ring
  have b2 := mul2 K O _ _ _ _ (O.mul_nonneg _ _ r0 (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ r0 r0) v0) (O.mul_nonneg _ _ r0 (O.mul_nonneg _ _ g0 (O.mul_nonneg _ _ v0 v0)))))
    (TwistGap.sq0 K O (δ n)) a3 hd
  have b3 := O.mul_nonneg _ _ q0 (to_sub K O _ _ b2)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ b1) b3) ?_
  unfold er
  generalize K.mul (K.add (h (n + 1)) (K.neg (h n))) (K.add (h (n + 1)) (K.neg (h n))) = y1
  generalize K.mul (δ n) (δ n) = y2
  generalize K.add (K.mul (ei K) (K.mul (Kc K k M) (K.mul (u n) (u n)))) (K.mul (K.mul (tw K) (th K)) (K.mul (u (n + 1)) (u (n + 1)))) = y3
  generalize K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul (u (n + 1)) (u (n + 1)))) (K.mul (th K) (K.mul (g n) (K.mul (K.mul (u (n + 1)) (u (n + 1))) (K.mul (u (n + 1)) (u (n + 1))))))) = y4
  generalize K.mul (K.add (K.mul (ei K) (Kc K k M)) (K.mul (K.mul (tw K) (th K)) G)) (K.mul (u n) (u n)) = y5
  generalize K.mul (th K) (K.add (K.mul (K.mul (th K) (th K)) (K.mul G (K.mul (u n) (u n)))) (K.mul (th K) (K.mul (K.mul G G) (K.mul (u n) (K.mul (u n) (u n)))))) = y6
  lib_ring

end TwRest
#print axioms TwRest.um
#print axioms TwRest.ipb
#print axioms TwRest.tsize
#print axioms TwRest.dsq
#print axioms TwRest.kc0
#print axioms TwRest.ersize
