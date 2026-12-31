/-
  ym/TwFull — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 59): one mode at one step of the background, with the
  net gain of ym/TwPhase.
  As in ym/TwWhole, but the lowering minus the loss of the link is the one which ym/TwPhase.net gives for the complex background:
  3 δ_i = (4 − 2 q)(f_i·n')², n' the direction of the chords at the later time.
    spl      (f·n')² = U'² (f·e)²
    coef2    **2 (4 − 2 q) U'² ≥ 6 U² − V**, V = 6 L U U' (U + U') + U'² y, y = U U' |e|²
    full     **Σ_i (−3 u' δ_i + P t² + Q δ_i²) ≤ −U⁵ nt(3, 8 T θ (1 + η)) + 2 r1 + Q (δ_1² + δ_2²) + z |e|²**,
             z = 3 U² (1 + L U U') + U' x, 2 x = V
  The cost 10 ζ of the phases is not in this sum; it is taken out of the chain by ym/TwShift.  The hypotheses are those of ym/TwWhole.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwShift

namespace TwFull

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (mul2)
open TwFrame (dot)
open TwCoef (sc)
open TwCost (Pc r1)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- twice the defect of the coefficient -/
def Vd (U U' L y : R) : R := K.add (K.mul (K.mul (K.add K.one (tw K)) (tw K)) (K.mul (K.mul L (K.mul U U')) (K.add U U'))) (K.mul (K.mul U' U') y)
/-- the shortfall -/
def z2 (U U' L hf y : R) : R := K.add (K.mul (K.mul (K.add K.one (tw K)) (K.mul U U)) (K.add K.one (K.mul L (K.mul U U')))) (K.mul U' (K.mul hf (Vd K U U' L y)))

theorem spl (a e : R × R × R) (U' c : R) (f : R × R × R) (hf : dot K f a = K.zero) :
    K.mul c (K.mul (dot K f (sc K U' (TwFrame.add K a e))) (dot K f (sc K U' (TwFrame.add K a e)))) = K.mul (K.mul c (K.mul U' U')) (K.mul (dot K f e) (dot K f e)) := by
  rw [TwCoef.fn K a e U' f hf]
  generalize dot K f e = x
  lib_ring

/-- **the coefficient of the gain** -/
theorem coef2 (a e : R × R × R) (U U' : R) (hU : K.mul (K.mul U U) (dot K a a) = K.one) (hU' : K.mul (K.mul U' U') (dot K (TwFrame.add K a e) (TwFrame.add K a e)) = K.one)
    (q hf L : R) (h1 : O.le K.zero K.one) (U0 : O.le K.zero U) (U0' : O.le K.zero U') (q0 : O.le K.zero q) (hh : K.mul (tw K) hf = K.one) (hf0 : O.le K.zero hf)
    (hq : K.mul q (K.add K.one (dot K (sc K U a) (sc K U' (TwFrame.add K a e)))) = K.one) (hy : O.le (K.mul (K.mul U U') (dot K e e)) (tw K))
    (hi : O.le U (K.add U' (K.mul L (K.mul U U')))) :
    O.le (K.add (K.mul (tw K) (K.mul (K.add K.one (tw K)) (K.mul U U))) (K.neg (Vd K U U' L (K.mul (K.mul U U') (dot K e e)))))
      (K.mul (tw K) (K.mul (K.add (fo K) (K.neg (K.mul (tw K) q))) (K.mul U' U'))) := by
  have b := TwCoef.qb K O a e U U' hU hU' q hf U0 U0' q0 hh hf0 hq hy
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have c6 := O.mul_nonneg _ _ (nn_add K O _ _ h1 t0) t0
  have c := nn_add K O _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O U') (to_sub K O _ _ b)) (O.mul_nonneg _ _ c6 (O.mul_nonneg _ _ (nn_add K O _ _ U0 U0') (to_sub K O _ _ hi)))
  refine of_cert K O _ _ _ c ?_
  unfold Vd
  generalize K.mul (K.mul U U') (dot K e e) = y
  unfold fo tw
  lib_ring

/-- **one mode at one step** -/
theorem full (h1 : O.le K.zero K.one) (a e f1 f2 : R × R × R) (L l U U' g g' h h' u u' η lam ρ θ s hf q T k Q δ1 δ2 : R)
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
    (d1 : K.mul (K.add K.one (tw K)) δ1 = K.mul (K.add (fo K) (K.neg (K.mul (tw K) q))) (K.mul (dot K f1 (sc K U' (TwFrame.add K a e))) (dot K f1 (sc K U' (TwFrame.add K a e)))))
    (d2 : K.mul (K.add K.one (tw K)) δ2 = K.mul (K.add (fo K) (K.neg (K.mul (tw K) q))) (K.mul (dot K f2 (sc K U' (TwFrame.add K a e))) (dot K f2 (sc K U' (TwFrame.add K a e))))) :
    O.le (K.add (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ1))) (K.mul (Pc K u u' T k) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))) (K.mul Q (K.mul δ1 δ1)))
        (K.add (K.add (K.neg (K.mul (K.add K.one (tw K)) (K.mul u' δ2))) (K.mul (Pc K u u' T k) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h))))) (K.mul Q (K.mul δ2 δ2))))
      (K.add (K.neg (K.mul (K.mul U (K.mul (K.mul U U) (K.mul U U))) (nt K e.1 e.2.1 e.2.2 (K.add K.one (tw K)) (K.mul (tw K) (K.mul (K.mul (fo K) T) (K.mul θ (K.add K.one η)))) a.1 a.2.1 a.2.2)))
        (K.add (K.add (K.mul (tw K) (r1 K e.1 e.2.1 e.2.2 η lam θ s U T k (K.mul (K.add K.one (K.mul L U')) (K.add K.one (K.mul L U'))))) (K.mul Q (K.add (K.mul δ1 δ1) (K.mul δ2 δ2))))
          (K.mul (z2 K U U' L hf (K.mul (K.mul U U') (dot K e e))) (sq3 K e.1 e.2.1 e.2.2)))) := by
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
  have kp := TwWhole.kap K O a.1 a.2.1 a.2.2 e.1 e.2.1 e.2.2 L l U U' L0 l0 hl U0 U0' hU hU' hL h1 u' u0' uU'
  have V0 : O.le K.zero (Vd K U U' L (K.mul (K.mul U U') (dot K e e))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 t0) t0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ L0 (O.mul_nonneg _ _ U0 U0')) (nn_add K O _ _ U0 U0')))
      (O.mul_nonneg _ _ (TwistGap.sq0 K O U') y0)
  have x0 := O.mul_nonneg _ _ hf0 V0
  have cf := coef2 K O a e U U' hU hU' q hf L h1 U0 U0' q0 hh hf0 hq hy i1
  have cc : O.le (K.add (K.mul (K.add K.one (tw K)) (K.mul U U)) (K.neg (K.mul hf (Vd K U U' L (K.mul (K.mul U U') (dot K e e))))))
      (K.mul (K.add (fo K) (K.neg (K.mul (tw K) q))) (K.mul U' U')) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ hf0 (to_sub K O _ _ cf)) ?_
    generalize Vd K U U' L (K.mul (K.mul U U') (dot K e e)) = X
    have f : ∀ c v : R, K.mul hf (K.add (K.mul (tw K) c) (K.neg (K.add (K.mul (tw K) v) (K.neg X)))) =
        K.add (K.mul (K.mul (tw K) hf) (K.add c (K.neg v))) (K.mul hf X) := fun c v => by
      generalize tw K = t
      lib_ring
    rw [f, hh]
    generalize K.mul hf X = x
    generalize K.mul (K.add K.one (tw K)) (K.mul U U) = v
    generalize K.mul (K.add (fo K) (K.neg (K.mul (tw K) q))) (K.mul U' U') = c
    lib_ring
  have j := TwSize.jl K O h1 u' U U' L _ _ u0' x0 lo' uU' i1 cc
  have LUU := O.mul_nonneg _ _ L0 (O.mul_nonneg _ _ U0 U0')
  have z0 : O.le K.zero (z2 K U U' L hf (K.mul (K.mul U U') (dot K e e))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 t0) (TwistGap.sq0 K O U)) (nn_add K O _ _ h1 LUU)) (O.mul_nonneg _ _ U0' x0)
  have tt := TwPhas.site K O h1 g g' h h' u ρ a.1 a.2.1 a.2.2 e.1 e.2.1 e.2.2 gh gh' hm hm' g0 g0' hu r1' hr
  rw [spl K a e U' _ f1 n1] at d1
  rw [spl K a e U' _ f2 n2] at d2
  have sm := TwCoef.sm K a e U f1 f2 hF
  rw [TwFrame.dc K e f1, TwFrame.dc K e f2] at sm
  exact TwSize.two3 K O e.1 e.2.1 e.2.2 a.1 a.2.1 a.2.2 η lam ρ θ s U u u' (K.add h' (K.neg h)) T k _ he lam0 η0 th0 hθ hs s0 u0 uU tt T0 k0
    (TwistGap.sq0 K O (K.add K.one (K.mul L U'))) kp hU h1 (K.add K.one (tw K)) _ _ Q δ1 δ2 _ _ z0 j d1 d2 sm

end TwFull
#print axioms TwFull.spl
#print axioms TwFull.coef2
#print axioms TwFull.full
