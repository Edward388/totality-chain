/-
  ym/TwTwin — T45, CL1-b3 (Band, large boxes, step 47m-16j): **gain and cost of one site with the masses of both sites**.
  δ = w w' X is the lowering of ym/TwAnti for the field of ym/TwLift and the defect of the link in ym/TwOver.link; w, w' are the inverses of the masses
  m, m' of neighbouring sites, u, u' the inverse rates.
    cube     κ u ≤ u' gives κ³ u³ ≤ u'³
    gain2    **u' δ ≥ κ³ u⁵ X**
    site2    **ym/TwSite.site for this δ, with the constant κ³**
  So at one site the lowering of the diagonal (4 δ), the links (1 − δ) and the cost of the changing mass are all given by the numbers of the mode, and
  the gain outweighs the cost for κ³ ≥ 3/4 (ym/TwSite.dpos).  Not treated: the errors of second order listed in ym/TwOver and ym/TwStep, the terms of
  higher order of ym/TwLead, the sum over the sites and over the modes.  Over every ordered commutative ring; the inverses are hypotheses.
  Lean 4 core only, no axioms.
-/
import ym.TwOver

namespace TwTwin

open YMChain QBinom UVRec
open GaussLoss hiding dt
open TwAng (ip sq3 nt)
open TwSite (u5 al be qr ei th)
open TwPola (xx)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cube (κ u u' : R) (k0 : O.le K.zero κ) (u0 : O.le K.zero u) (hk : O.le (K.mul κ u) u') :
    O.le (K.mul (K.mul κ (K.mul κ κ)) (K.mul u (K.mul u u))) (K.mul u' (K.mul u' u')) := by
  have a := O.mul_nonneg _ _ k0 u0
  have q := TwGroup.mul2 K O _ _ _ _ a a hk hk
  have c := TwGroup.mul2 K O _ _ _ _ a (O.mul_nonneg _ _ a a) hk q
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) c
  lib_ring

/-- **the gain with both masses** -/
theorem gain2 (h1 : O.le K.zero K.one) (g g' u u' m m' w w' X κ : R) (g0 : O.le K.zero g) (g0' : O.le K.zero g') (u0 : O.le K.zero u) (u0' : O.le K.zero u')
    (X0 : O.le K.zero X) (k0 : O.le K.zero κ) (hm : K.mul (K.add K.one g) m = K.mul g g) (hm' : K.mul (K.add K.one g') m' = K.mul g' g')
    (hu : K.mul u g = K.one) (hu' : K.mul u' g' = K.one) (hw : K.mul m w = K.one) (hw' : K.mul m' w' = K.one) (hk : O.le (K.mul κ u) u') :
    O.le (K.mul (K.mul κ (K.mul κ κ)) (K.mul (u5 K u) X)) (K.mul u' (K.mul (K.mul w w') X)) := by
  have r := TwPola.rate K g u m w hm hu hw
  have r' := TwPola.rate K g' u' m' w' hm' hu' hw'
  have uu := O.mul_nonneg _ _ u0 u0
  have p1 := O.mul_nonneg _ _ (to_sub K O _ _ (cube K O κ u u' k0 u0 hk)) (O.mul_nonneg _ _ uu X0)
  have p2 := O.mul_nonneg _ _ (nn_add K O _ _ (nn_add K O _ _ g0 g0') (O.mul_nonneg _ _ g0 g0')) (O.mul_nonneg _ _ (O.mul_nonneg _ _ u0' (O.mul_nonneg _ _ u0' u0')) (O.mul_nonneg _ _ uu X0))
  rw [r, r']
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
  unfold u5
  lib_ring

/-- **one site with the numbers of the mode** -/
theorem site2 (h1 : O.le K.zero K.one) (g g' h h' u u' w w' ρ s κ a1 a2 a3 e1 e2 e3 : R) (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one)
    (hm : K.add (K.add K.one g) h = K.add (tw K) (sq3 K a1 a2 a3)) (hm' : K.add (K.add K.one g') h' = K.add (tw K) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)))
    (g0 : O.le K.zero g) (g0' : O.le K.zero g') (u0 : O.le K.zero u) (u0' : O.le K.zero u') (hu : K.mul u g = K.one) (hu' : K.mul u' g' = K.one)
    (r1 : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g') (s0 : O.le K.zero s) (k0 : O.le K.zero κ)
    (hw : K.mul (sq3 K a1 a2 a3) w = K.one) (hw' : K.mul (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) w' = K.one) (hk : O.le (K.mul κ u) u') :
    O.le (K.mul (u5 K u) (K.add (nt K e1 e2 e3 (al K (qr K ρ) s (K.mul κ (K.mul κ κ))) (be K s) a1 a2 a3)
        (K.neg (K.mul (ei K) (K.mul (K.add K.one s) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))))))
      (K.mul (K.mul (qr K ρ) s) (K.add (K.mul (K.mul (th K) (th K)) (K.mul u' (K.mul (K.mul w w') (xx K a1 a2 a3 e1 e2 e3))))
        (K.neg (K.mul (ei K) (K.mul (K.mul u (K.mul u u)) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h)))))))) :=
  TwSite.site K O h1 g g' h h' u _ ρ s _ a1 a2 a3 e1 e2 e3 gh gh' hm hm' g0 g0' u0 hu r1 hr s0
    (gain2 K O h1 g g' u u' _ _ w w' _ κ g0 g0' u0 u0' (TwOrb.cs K O e1 e2 e3 a1 a2 a3) k0 (TwPhas.mass K g h _ gh hm).symm (TwPhas.mass K g' h' _ gh' hm').symm hu hu' hw hw' hk)

end TwTwin
#print axioms TwTwin.cube
#print axioms TwTwin.gain2
#print axioms TwTwin.site2
