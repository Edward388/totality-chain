/-
  ym/TwPola — T45, CL1-b3 (Band, large boxes, step 47m-16g): **the polarisation which gains, and the size of its gain**.
  a are the numbers of a mode, m = |a|², e the change of the background, X = m |e|² − (a·e)², p = m e − (a·e) a.
    orth     p is transverse: a·p = 0
    leng     |p|² = m X
    along    e·p = X, so (e·p)² = X² and **m (e·p)² = X |p|²**: the unit vector along p has (e·p)²/|p|² = X/m
    rate     for (1 + g) m = g², u g = 1, m w = 1: w = (1 + g) u²
    gain     **with δ = w Y, m Y = X and u' ≥ κ u: u' δ ≥ κ u⁵ X**, the hypothesis hg of ym/TwSite
    whole    ym/TwSite.site with this gain
  The lowering of the action of one step in ym/TwAnti is 4 w |Σ ē u|², so for the polarisation along p it is 4 δ with δ = w Y; that the lowering of
  the chain is this number for the complex fields of a box (with phases in place of real numbers) is not proved here.  The terms of higher order and the
  sum along the chain are open as in ym/TwSite.  Over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.TwSite

namespace TwPola

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwSite (u5 al be qr ei th)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- x·y -/
def dt (x1 x2 x3 y1 y2 y3 : R) : R := K.add (K.mul x1 y1) (K.add (K.mul x2 y2) (K.mul x3 y3))
/-- one component of p -/
def pc (m c e a : R) : R := K.add (K.mul m e) (K.neg (K.mul c a))
/-- |a|² |e|² − (a·e)² -/
def xx (a1 a2 a3 e1 e2 e3 : R) : R := K.add (K.mul (sq3 K a1 a2 a3) (sq3 K e1 e2 e3)) (K.neg (ip K e1 e2 e3 a1 a2 a3))

/-- **transverse** -/
theorem orth (a1 a2 a3 e1 e2 e3 : R) : dt K a1 a2 a3 (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e1 a1) (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e2 a2)
    (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e3 a3) = K.zero := by
  unfold dt pc sq3
  lib_ring
/-- the length -/
theorem leng (a1 a2 a3 e1 e2 e3 : R) : sq3 K (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e1 a1) (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e2 a2)
    (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e3 a3) = K.mul (sq3 K a1 a2 a3) (xx K a1 a2 a3 e1 e2 e3) := by
  unfold xx ip dt pc sq3
  lib_ring
/-- along the change of the background -/
theorem along (a1 a2 a3 e1 e2 e3 : R) : dt K e1 e2 e3 (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e1 a1) (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e2 a2)
    (pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e3 a3) = xx K a1 a2 a3 e1 e2 e3 := by
  unfold xx ip dt pc sq3
  lib_ring

/-- **the inverse of the mass** -/
theorem rate (g u m w : R) (hm : K.mul (K.add K.one g) m = K.mul g g) (hu : K.mul u g = K.one) (hw : K.mul m w = K.one) : w = K.mul (K.add K.one g) (K.mul u u) := by
  have e1 : w = K.mul (K.mul (K.mul u g) (K.mul u g)) w := by
    rw [hu]
    lib_ring
  have e2 : K.mul (K.mul (K.mul u g) (K.mul u g)) w = K.mul (K.mul u u) (K.mul (K.mul g g) w) := by lib_ring
  have e3 : K.mul (K.mul u u) (K.mul (K.mul (K.add K.one g) m) w) = K.mul (K.mul (K.add K.one g) (K.mul u u)) (K.mul m w) := by lib_ring
  have e4 : K.mul (K.mul (K.add K.one g) (K.mul u u)) K.one = K.mul (K.add K.one g) (K.mul u u) := by lib_ring
  rw [e1, e2, ← hm, e3, hw, e4]

/-- **the gain** -/
theorem gain (h1 : O.le K.zero K.one) (g u u' m w X Y κ : R) (g0 : O.le K.zero g) (u0 : O.le K.zero u) (X0 : O.le K.zero X) (k0 : O.le K.zero κ)
    (hm : K.mul (K.add K.one g) m = K.mul g g) (hu : K.mul u g = K.one) (hw : K.mul m w = K.one) (hY : K.mul m Y = X) (hk : O.le (K.mul κ u) u') :
    O.le (K.mul κ (K.mul (u5 K u) X)) (K.mul u' (K.mul w Y)) := by
  have rw' := rate K g u m w hm hu hw
  have eY : K.mul w Y = K.mul (K.mul w w) X := by
    have a : K.mul w Y = K.mul (K.mul m w) (K.mul w Y) := by
      rw [hw]
      lib_ring
    have b : K.mul (K.mul m w) (K.mul w Y) = K.mul (K.mul w w) (K.mul m Y) := by lib_ring
    rw [a, b, hY]
  have uu := O.mul_nonneg _ _ u0 u0
  have u4 := O.mul_nonneg _ _ uu uu
  have gg := O.mul_nonneg _ _ (nn_add K O _ _ (nn_add K O _ _ g0 g0) (O.mul_nonneg _ _ g0 g0)) (O.mul_nonneg _ _ u4 X0)
  have G := nn_add K O _ _ h1 g0
  have p1 := O.mul_nonneg _ _ (to_sub K O _ _ hk) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ G G) u4) X0)
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 u0) gg
  rw [eY, rw']
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
  unfold u5
  lib_ring

/-- **one site with the gain of the polarisation along p** -/
theorem whole (h1 : O.le K.zero K.one) (g g' h h' u u' w Y ρ s κ a1 a2 a3 e1 e2 e3 : R) (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one)
    (hm : K.add (K.add K.one g) h = K.add (tw K) (sq3 K a1 a2 a3)) (hm' : K.add (K.add K.one g') h' = K.add (tw K) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)))
    (g0 : O.le K.zero g) (g0' : O.le K.zero g') (u0 : O.le K.zero u) (hu : K.mul u g = K.one) (r1 : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g')
    (s0 : O.le K.zero s) (k0 : O.le K.zero κ) (hw : K.mul (sq3 K a1 a2 a3) w = K.one) (hY : K.mul (sq3 K a1 a2 a3) Y = xx K a1 a2 a3 e1 e2 e3) (hk : O.le (K.mul κ u) u') :
    O.le (K.mul (u5 K u) (K.add (nt K e1 e2 e3 (al K (qr K ρ) s κ) (be K s) a1 a2 a3) (K.neg (K.mul (ei K) (K.mul (K.add K.one s) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))))))
      (K.mul (K.mul (qr K ρ) s) (K.add (K.mul (K.mul (th K) (th K)) (K.mul u' (K.mul w Y)))
        (K.neg (K.mul (ei K) (K.mul (K.mul u (K.mul u u)) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h)))))))) :=
  TwSite.site K O h1 g g' h h' u _ ρ s κ a1 a2 a3 e1 e2 e3 gh gh' hm hm' g0 g0' u0 hu r1 hr s0
    (gain K O h1 g u u' _ w _ Y κ g0 u0 (TwOrb.cs K O e1 e2 e3 a1 a2 a3) k0 (TwPhas.mass K g h _ gh hm).symm hu hw hY hk)

end TwPola
#print axioms TwPola.orth
#print axioms TwPola.leng
#print axioms TwPola.along
#print axioms TwPola.rate
#print axioms TwPola.gain
#print axioms TwPola.whole
