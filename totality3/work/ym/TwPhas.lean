/-
  ym/TwPhas — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 42): the change of the rate of a chain in terms of
  the change of its mass and of the phases.
  G = 1 + g is the rate of the mass m, h G = 1, G + h = 2 + m; G', h', m' belong to the next site, t = h' − h.
    mass     **g² = (1 + g) m**
    chg      **t (g + g' + g g') = −(m' − m)**
    sqr      t² (g + g')² ≤ (m' − m)²
    cost     for (1 − ρ) g ≤ g' and 0 ≤ ρ ≤ 1: (2 − ρ)² t² ≤ u² (m' − m)², u = 1/g
    diff     for m = |a|², m' = |a'|²: **m' − m = (2 a + e)·e**, e = a' − a
    site     together: (2 − ρ)² t² ≤ u² ((2 a + e)·e)²
  For a mode of the box a is the vector of the numbers 2 sin of half the phases.  With ρ and e small this is t² ≈ (a·e)²/g², so that the cost
  (2/3) t²/g³ of ym/TwLead is (2/3)(a·e)²/g⁵, the form of ym/TwGrow with β = 4/3 for two polarisations.  That a may be replaced by the phases themselves
  and g by |a| is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwEnds

namespace TwPhas

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable (g g' h h' m m' : R) (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one)
  (hm : K.add (K.add K.one g) h = K.add (tw K) m) (hm' : K.add (K.add K.one g') h' = K.add (tw K) m')

include gh hm in
/-- **the rate and the mass** -/
theorem mass : K.mul g g = K.mul (K.add K.one g) m := by
  have e : m = K.add (K.add (K.add K.one g) h) (K.neg (tw K)) := by
    rw [hm]
    generalize tw K = t
    lib_ring
  have f : K.mul (K.add K.one g) (K.add (K.add (K.add K.one g) h) (K.neg (tw K))) = K.add (K.mul (K.add K.one g) (K.add (K.add K.one g) (K.neg (tw K)))) (K.mul h (K.add K.one g)) := by
    generalize tw K = t
    lib_ring
  rw [e, f, gh]
  unfold tw
  lib_ring

include gh gh' hm hm' in
/-- **the change of the rate** -/
theorem chg : K.mul (K.add h' (K.neg h)) (K.add (K.add g g') (K.mul g g')) = K.neg (K.add m' (K.neg m)) := by
  have e : K.add m' (K.neg m) = K.add (K.add (K.add K.one g') h') (K.neg (K.add (K.add K.one g) h)) := by
    rw [hm, hm']
    generalize tw K = t
    lib_ring
  have f : K.mul (K.add h' (K.neg h)) (K.add (K.add g g') (K.mul g g')) =
      K.add (K.add (K.mul (K.mul h' (K.add K.one g')) (K.add K.one g)) (K.neg (K.mul (K.mul h (K.add K.one g)) (K.add K.one g')))) (K.add h (K.neg h')) := by lib_ring
  rw [e, f, gh, gh']
  lib_ring

variable (g0 : O.le K.zero g) (g0' : O.le K.zero g')

include gh gh' hm hm' g0 g0' in
theorem sqr : O.le (K.mul (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))) (K.mul (K.add g g') (K.add g g'))) (K.mul (K.add m' (K.neg m)) (K.add m' (K.neg m))) := by
  have e := chg K g g' h h' m m' gh gh' hm hm'
  have s0 := nn_add K O _ _ g0 g0'
  have p0 := O.mul_nonneg _ _ g0 g0'
  have c := O.mul_nonneg _ _ (TwistGap.sq0 K O (K.add h' (K.neg h))) (O.mul_nonneg _ _ p0 (nn_add K O _ _ (nn_add K O _ _ s0 s0) p0))
  refine of_cert K O _ _ _ c ?_
  have f : K.mul (K.add m' (K.neg m)) (K.add m' (K.neg m)) = K.mul (K.neg (K.add m' (K.neg m))) (K.neg (K.add m' (K.neg m))) := by lib_ring
  rw [f, ← e]
  generalize K.add h' (K.neg h) = t
  lib_ring

include gh gh' hm hm' g0 g0' in
/-- **the square of the change** -/
theorem cost (u ρ : R) (hu : K.mul u g = K.one) (h1 : O.le K.zero K.one) (r1 : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g') :
    O.le (K.mul (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))
      (K.mul (K.mul u u) (K.mul (K.add m' (K.neg m)) (K.add m' (K.neg m)))) := by
  have a := sqr K O g g' h h' m m' gh gh' hm hm' g0 g0'
  have r2 : O.le K.zero (K.add (tw K) (K.neg ρ)) := of_cert K O _ _ _ (nn_add K O _ _ h1 (to_sub K O _ _ r1)) (by
    unfold tw
    lib_ring)
  have b : O.le (K.mul (K.add (tw K) (K.neg ρ)) g) (K.add g g') := of_cert K O _ _ _ (to_sub K O _ _ hr) (by
    unfold tw
    lib_ring)
  have b0 := O.mul_nonneg _ _ r2 g0
  have b2 := mul2 K O _ _ _ _ b0 b0 b b
  have c := O.mul_nonneg _ _ (TwistGap.sq0 K O u) (nn_add K O _ _ (to_sub K O _ _ a) (O.mul_nonneg _ _ (TwistGap.sq0 K O (K.add h' (K.neg h))) (to_sub K O _ _ b2)))
  refine of_cert K O _ _ _ c ?_
  generalize K.add h' (K.neg h) = t
  generalize K.add m' (K.neg m) = d
  generalize K.add (tw K) (K.neg ρ) = q
  generalize K.add g g' = s
  have e : K.mul (K.mul u u) (K.add (K.add (K.mul d d) (K.neg (K.mul (K.mul t t) (K.mul s s)))) (K.mul (K.mul t t) (K.add (K.mul s s) (K.neg (K.mul (K.mul q g) (K.mul q g)))))) =
      K.add (K.mul (K.mul u u) (K.mul d d)) (K.neg (K.mul (K.mul (K.mul u g) (K.mul u g)) (K.mul (K.mul q q) (K.mul t t)))) := by lib_ring
  rw [e, hu]
  lib_ring
end

/-- **the change of the mass in the phases** -/
theorem diff (a1 a2 a3 e1 e2 e3 : R) : K.add (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) (K.neg (sq3 K a1 a2 a3)) =
    K.add (K.mul (K.add (K.mul (tw K) a1) e1) e1) (K.add (K.mul (K.add (K.mul (tw K) a2) e2) e2) (K.mul (K.add (K.mul (tw K) a3) e3) e3)) := by
  unfold sq3 tw
  lib_ring

/-- **one site in the phases** -/
theorem site (h1 : O.le K.zero K.one) (g g' h h' u ρ a1 a2 a3 e1 e2 e3 : R) (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one)
    (hm : K.add (K.add K.one g) h = K.add (tw K) (sq3 K a1 a2 a3)) (hm' : K.add (K.add K.one g') h' = K.add (tw K) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)))
    (g0 : O.le K.zero g) (g0' : O.le K.zero g') (hu : K.mul u g = K.one) (r1 : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g') :
    O.le (K.mul (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))
      (K.mul (K.mul u u) (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3))) := by
  have c := cost K O g g' h h' _ _ gh gh' hm hm' g0 g0' u ρ hu h1 r1 hr
  rw [diff] at c
  exact c

end TwPhas
#print axioms TwPhas.mass
#print axioms TwPhas.chg
#print axioms TwPhas.sqr
#print axioms TwPhas.cost
#print axioms TwPhas.diff
#print axioms TwPhas.site
