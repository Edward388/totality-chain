/-
  ym/TwWhole — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 54): one mode at one step of the background, gain
  and cost of both polarisations, from the chords and the rates alone.
  a the chords, e their change, L a bound of |e| with an inverse, U = 1/|a|, U' = 1/|a + e|, g, g' the rates of the masses |a|², |a + e|², u, u' their
  inverses, t = h' − h, f_1, f_2 a frame across a, and 3 δ_i = 4 U² (f_i·e)² − 2 q (f_i·n')² the lowering of ym/TwStep minus the loss of the link.
    rates    U' ≤ U + L U U', u'² ≤ (1 + L U')² U², u ≤ U, U' ≤ u' + 1
    zz       the shortfall z = 3 U² (1 + L U U') + U' x, 2 x = U² X, X of ym/TwCoef.coef
    whole    **Σ_i (−3 u' δ_i + P t² + Q δ_i²) ≤ −U⁵ nt(3, 8 T θ (1 + η)) + 2 r1 + Q (δ_1² + δ_2²) + z |e|²**
  The hypotheses are the definitions of these numbers, |e|² U U' ≤ 2, and (1 − ρ) g ≤ g' with 4 ≤ θ (2 − ρ)²; 3 T = 1, so the second constant is 8/3 up
  to θ (1 + η).  The chords are real; the passage from the complex background to them, the sum over the time steps and over the modes, and the bound of the
  errors by the three kinds of ym/TwThird are not made here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwCoef

namespace TwWhole

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (mul2)
open TwFrame (dot)
open TwCoef (sc Xd)
open TwCost (Pc r1)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the shortfall -/
def zz (U U' L hf y : R) : R := K.add (K.mul (K.mul (K.add K.one (tw K)) (K.mul U U)) (K.add K.one (K.mul L (K.mul U U')))) (K.mul U' (K.mul hf (K.mul (K.mul U U) (Xd K U' L y))))

section
variable (a1 a2 a3 e1 e2 e3 L l U U' : R) (L0 : O.le K.zero L) (l0 : O.le K.zero l) (hl : K.mul L l = K.one) (U0 : O.le K.zero U) (U0' : O.le K.zero U')
  (hU : K.mul (K.mul U U) (sq3 K a1 a2 a3) = K.one) (hU' : K.mul (K.mul U' U') (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) = K.one) (hL : O.le (sq3 K e1 e2 e3) (K.mul L L))

include L0 l0 hl U0 U0' hU hU' hL in
/-- the other direction of ym/TwSize.inv2 -/
theorem inv2' (h1 : O.le K.zero K.one) : O.le U' (K.add U (K.mul L (K.mul U U'))) := by
  have z : ∀ x y : R, K.add (K.add x y) (K.neg y) = x := fun x y => by lib_ring
  have p := TwSize.inv2 K O (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) (K.neg e1) (K.neg e2) (K.neg e3) L l U' U L0 l0 hl U0' U0 hU' (by
    rw [z, z, z]
    exact hU) (by
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) hL
    unfold sq3
    lib_ring) h1
  refine O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_)
  lib_ring

include L0 l0 hl U0 U0' hU hU' hL in
theorem kap (h1 : O.le K.zero K.one) (u' : R) (u0 : O.le K.zero u') (hu : O.le u' U') : O.le (K.mul u' u') (K.mul (K.mul (K.add K.one (K.mul L U')) (K.add K.one (K.mul L U'))) (K.mul U U)) := by
  have a := O.le_trans _ _ _ hu (inv2' K O a1 a2 a3 e1 e2 e3 L l U U' L0 l0 hl U0 U0' hU hU' hL h1)
  refine O.le_trans _ _ _ (mul2 K O _ _ _ _ u0 u0 a a) (R2aAbs.leq K O _ _ ?_)
  lib_ring
end

/-- **one mode at one step** -/
theorem whole (h1 : O.le K.zero K.one) (a e f1 f2 : R × R × R) (L l U U' g g' h h' u u' η lam ρ θ s hf q T k Q δ1 δ2 : R)
    (L0 : O.le K.zero L) (l0 : O.le K.zero l) (hl : K.mul L l = K.one) (hL : O.le (dot K e e) (K.mul L L))
    (U0 : O.le K.zero U) (U0' : O.le K.zero U') (hU : K.mul (K.mul U U) (dot K a a) = K.one) (hU' : K.mul (K.mul U' U') (dot K (TwFrame.add K a e) (TwFrame.add K a e)) = K.one)
    (g0 : O.le K.zero g) (g0' : O.le K.zero g') (u0 : O.le K.zero u) (u0' : O.le K.zero u') (hu : K.mul u g = K.one) (hu' : K.mul u' g' = K.one)
    (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one) (hm : K.add (K.add K.one g) h = K.add (tw K) (dot K a a))
    (hm' : K.add (K.add K.one g') h' = K.add (tw K) (dot K (TwFrame.add K a e) (TwFrame.add K a e))) (r1' : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g')
    (he : K.mul η lam = K.one) (lam0 : O.le K.zero lam) (η0 : O.le K.zero η) (th0 : O.le K.zero θ) (hθ : O.le (fo K) (K.mul θ (K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ)))))
    (hs : K.mul (fo K) s = K.one) (s0 : O.le K.zero s) (hh : K.mul (tw K) hf = K.one) (hf0 : O.le K.zero hf)
    (q0 : O.le K.zero q) (hq : K.mul q (K.add K.one (dot K (sc K U a) (sc K U' (TwFrame.add K a e)))) = K.one) (hy : O.le (K.mul (K.mul U U') (dot K e e)) (tw K))
    (T0 : O.le K.zero T) (k0 : O.le K.zero k) (n1 : dot K f1 a = K.zero) (n2 : dot K f2 a = K.zero)
    (hF : ∀ x, K.add (K.add (K.mul (dot K x f1) (dot K x f1)) (K.mul (dot K x f2) (dot K x f2))) (K.mul (dot K x (sc K U a)) (dot K x (sc K U a))) = dot K x x)
    (d1 : K.mul (K.add K.one (tw K)) δ1 = K.add (K.mul (K.mul (fo K) (K.mul U U)) (K.mul (dot K f1 e) (dot K f1 e)))
      (K.neg (K.mul (K.mul (tw K) q) (K.mul (dot K f1 (sc K U' (TwFrame.add K a e))) (dot K f1 (sc K U' (TwFrame.add K a e)))))))
    (d2 : K.mul (K.add K.one (tw K)) δ2 = K.add (K.mul (K.mul (fo K) (K.mul U U)) (K.mul (dot K f2 e) (dot K f2 e)))
      (K.neg (K.mul (K.mul (tw K) q) (K.mul (dot K f2 (sc K U' (TwFrame.add K a e))) (dot K f2 (sc K U' (TwFrame.add K a e))))))) :
    O.le (K.add (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ1))) (K.mul (Pc K u u' T k) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))) (K.mul Q (K.mul δ1 δ1)))
        (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ2))) (K.mul (Pc K u u' T k) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))) (K.mul Q (K.mul δ2 δ2))))
      (K.add (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (nt K e.1 e.2.1 e.2.2 (K.add K.one (tw K)) (K.mul (tw K) (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)))) a.1 a.2.1 a.2.2)))
        (K.add (K.add (K.mul (tw K) (r1 K e.1 e.2.1 e.2.2 η lam θ s U T k (K.mul (K.add K.one (K.mul L U')) (K.add K.one (K.mul L U'))))) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2))))
          (K.mul (zz K U U' L hf (K.mul (K.mul U U') (dot K e e))) (sq3 K e.1 e.2.1 e.2.2)))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have E0 : O.le K.zero (dot K e e) := nn_add K O _ _ (TwistGap.sq0 K O e.1) (nn_add K O _ _ (TwistGap.sq0 K O e.2.1) (TwistGap.sq0 K O e.2.2))
  have M0' : O.le K.zero (dot K (TwFrame.add K a e) (TwFrame.add K a e)) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have y0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0') E0
  have hg := TwPhas.mass K g h _ gh hm
  have hg' := TwPhas.mass K g' h' _ gh' hm'
  have uU := TwSize.up K O g u U _ g0 u0 U0 hu hU hg
  have uU' := TwSize.up K O g' u' U' _ g0' u0' U0' hu' hU' hg'
  have lo' := TwSize.low K O g' u' U' _ g0' u0' U0' M0' hu' hU' hg' h1
  have i1 := TwSize.inv2 K O a.1 a.2.1 a.2.2 e.1 e.2.1 e.2.2 L l U U' L0 l0 hl U0 U0' hU hU' hL h1
  have i2 := inv2' K O a.1 a.2.1 a.2.2 e.1 e.2.1 e.2.2 L l U U' L0 l0 hl U0 U0' hU hU' hL h1
  have kp := kap K O a.1 a.2.1 a.2.2 e.1 e.2.1 e.2.2 L l U U' L0 l0 hl U0 U0' hU hU' hL h1 u' u0' uU'
  have LU := O.mul_nonneg _ _ L0 U0'
  have X0 : O.le K.zero (Xd K U' L (K.mul (K.mul U U') (dot K e e))) := by
    refine O.le_trans _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (nn_add K O _ _ t0 y0) (nn_add K O _ _ (nn_add K O _ _ LU LU) (O.mul_nonneg _ _ LU LU))) y0) (R2aAbs.leq K O _ _ ?_)
    unfold Xd
    generalize K.mul (K.mul U U') (dot K e e) = y
    generalize tw K = t
    lib_ring
  have x0 := O.mul_nonneg _ _ hf0 (O.mul_nonneg _ _ (TwistGap.sq0 K O U) X0)
  have cf := TwCoef.coef K O a e U U' hU hU' q hf L h1 U0 U0' q0 hh hf0 hq hy i2
  have cc : O.le (K.add (K.mul (K.add K.one (tw K)) (K.mul U U)) (K.neg (K.mul hf (K.mul (K.mul U U) (Xd K U' L (K.mul (K.mul U U') (dot K e e)))))))
      (K.add (K.mul (fo K) (K.mul U U)) (K.neg (K.mul (tw K) (K.mul q (K.mul U' U'))))) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ hf0 (to_sub K O _ _ cf)) ?_
    generalize Xd K U' L (K.mul (K.mul U U') (dot K e e)) = X
    have f : ∀ c v : R, K.mul hf (K.add (K.mul (tw K) c) (K.neg (K.add (K.mul (tw K) v) (K.neg (K.mul (K.mul U U) X))))) =
        K.add (K.mul (K.mul (tw K) hf) (K.add c (K.neg v))) (K.mul hf (K.mul (K.mul U U) X)) := fun c v => by
      generalize tw K = t
      lib_ring
    rw [f, hh]
    generalize K.mul hf (K.mul (K.mul U U) X) = x
    generalize K.mul (K.add K.one (tw K)) (K.mul U U) = v
    generalize K.add (K.mul (fo K) (K.mul U U)) (K.neg (K.mul (tw K) (K.mul q (K.mul U' U')))) = c
    lib_ring
  have j := TwSize.jl K O h1 u' U U' L _ _ u0' x0 lo' uU' i1 cc
  have LUU := O.mul_nonneg _ _ L0 (O.mul_nonneg _ _ U0 U0')
  have z0 : O.le K.zero (zz K U U' L hf (K.mul (K.mul U U') (dot K e e))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 t0) (TwistGap.sq0 K O U)) (nn_add K O _ _ h1 LUU)) (O.mul_nonneg _ _ U0' x0)
  have tt := TwPhas.site K O h1 g g' h h' u ρ a.1 a.2.1 a.2.2 e.1 e.2.1 e.2.2 gh gh' hm hm' g0 g0' hu r1' hr
  rw [TwCoef.split K a e U' q (K.mul U U) f1 n1] at d1
  rw [TwCoef.split K a e U' q (K.mul U U) f2 n2] at d2
  have sm := TwCoef.sm K a e U f1 f2 hF
  rw [TwFrame.dc K e f1, TwFrame.dc K e f2] at sm
  exact TwSize.two3 K O e.1 e.2.1 e.2.2 a.1 a.2.1 a.2.2 η lam ρ θ s U u u' (K.add h' (K.neg h)) T k _ he lam0 η0 th0 hθ hs s0 u0 uU tt T0 k0
    (TwistGap.sq0 K O (K.add K.one (K.mul L U'))) kp hU h1 (K.add K.one (tw K)) _ _ Q δ1 δ2 _ _ z0 j d1 d2 sm

end TwWhole
#print axioms TwWhole.inv2'
#print axioms TwWhole.kap
#print axioms TwWhole.whole
