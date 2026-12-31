/-
  ym/TwCoef — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 53): the lowering of the diagonal minus the loss of
  the link, for real chords.
  a' = a + e, U² |a|² = 1, U'² |a'|² = 1, n = U a, n' = U' a' the directions, q (1 + n·n') = 1, f a polarisation with f·n = 0, E = |e|², y = U U' E ≤ 2.
    fn       **f·n' = U' (f·e)**: so the loss 2 q (f·n')² of ym/TwFrame.lnk is 2 q U'² (f·e)²
    nn2      2 n·n' = 2 + U U' ((S − S')² − E), S and S' the lengths
    qb       4 q ≤ 2 + y
    coef     **2 (4 U² − 2 q U'²) ≥ 6 U² − U² X**, X = (2 + y)(1 + L U')² − 2, when U' ≤ U + L U U'
    split    4 U² (f·e)² − 2 q (f·n')² = (4 U² − 2 q U'²)(f·e)²
    sm       (e·f_1)² + (e·f_2)² = E − U² (a·e)² for a frame f_1, f_2, n
  X is small when L U' and U U' E are.  With ym/TwSize this is the coefficient 3 U³ of the gain.  The vectors are real here: the background of the slice
  is complex, d = exp(i θ) − 1, and the passage from it to the chords is not made here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwSize

namespace TwCoef

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3)
open TwGroup (mul2)
open TwFrame (dot)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a multiple of a vector -/
def sc (u : R) (x : R × R × R) : R × R × R := (K.mul u x.1, K.mul u x.2.1, K.mul u x.2.2)

theorem dot_sc (u : R) (x y : R × R × R) : dot K x (sc K u y) = K.mul u (dot K x y) := by
  show K.add (K.mul x.1 (K.mul u y.1)) (K.add (K.mul x.2.1 (K.mul u y.2.1)) (K.mul x.2.2 (K.mul u y.2.2))) = _
  unfold dot
  lib_ring

variable (a e : R × R × R) (U U' : R)

/-- **the new direction seen by an old polarisation** -/
theorem fn (f : R × R × R) (hf : dot K f a = K.zero) : dot K f (sc K U' (TwFrame.add K a e)) = K.mul U' (dot K f e) := by
  rw [dot_sc, TwFrame.dot_add, hf]
  lib_ring

theorem split (q w : R) (f : R × R × R) (hf : dot K f a = K.zero) :
    K.add (K.mul (K.mul (fo K) w) (K.mul (dot K f e) (dot K f e))) (K.neg (K.mul (K.mul (tw K) q) (K.mul (dot K f (sc K U' (TwFrame.add K a e))) (dot K f (sc K U' (TwFrame.add K a e)))))) =
    K.mul (K.add (K.mul (fo K) w) (K.neg (K.mul (tw K) (K.mul q (K.mul U' U'))))) (K.mul (dot K f e) (dot K f e)) := by
  rw [fn K a e U' f hf]
  generalize fo K = c
  generalize tw K = t
  lib_ring

/-- **the sum over the polarisations** -/
theorem sm (f1 f2 : R × R × R)
    (h : ∀ x, K.add (K.add (K.mul (dot K x f1) (dot K x f1)) (K.mul (dot K x f2) (dot K x f2))) (K.mul (dot K x (sc K U a)) (dot K x (sc K U a))) = dot K x x) :
    K.add (K.mul (dot K e f1) (dot K e f1)) (K.mul (dot K e f2) (dot K e f2)) =
    K.add (sq3 K e.1 e.2.1 e.2.2) (K.neg (K.mul (K.mul U U) (ip K e.1 e.2.1 e.2.2 a.1 a.2.1 a.2.2))) := by
  rw [TwFrame.trace K (sc K U a) f1 f2 h e, dot_sc]
  unfold dot sq3 ip
  lib_ring

variable (hU : K.mul (K.mul U U) (dot K a a) = K.one) (hU' : K.mul (K.mul U' U') (dot K (TwFrame.add K a e) (TwFrame.add K a e)) = K.one)

include hU hU' in
/-- **the angle of the two directions** -/
theorem nn2 : K.mul (tw K) (dot K (sc K U a) (sc K U' (TwFrame.add K a e))) =
    K.add (tw K) (K.mul (K.mul U U') (K.add (K.mul (K.add (K.mul U (dot K a a)) (K.neg (K.mul U' (dot K (TwFrame.add K a e) (TwFrame.add K a e)))))
      (K.add (K.mul U (dot K a a)) (K.neg (K.mul U' (dot K (TwFrame.add K a e) (TwFrame.add K a e)))))) (K.neg (dot K e e)))) := by
  have p : K.mul (tw K) (dot K a (TwFrame.add K a e)) = K.add (K.add (dot K a a) (dot K (TwFrame.add K a e) (TwFrame.add K a e))) (K.neg (dot K e e)) := by
    rw [TwFrame.dot_add, TwFrame.dot_add, TwFrame.dc K (TwFrame.add K a e) a, TwFrame.dc K (TwFrame.add K a e) e, TwFrame.dot_add, TwFrame.dot_add, TwFrame.dc K e a]
    unfold tw
    lib_ring
  have s : K.mul (tw K) (dot K (sc K U a) (sc K U' (TwFrame.add K a e))) = K.mul (K.mul U U') (K.mul (tw K) (dot K a (TwFrame.add K a e))) := by
    rw [dot_sc, TwFrame.dc K (sc K U a), dot_sc, TwFrame.dc K (TwFrame.add K a e) a]
    generalize tw K = t
    lib_ring
  rw [s, p]
  revert hU hU'
  generalize dot K (TwFrame.add K a e) (TwFrame.add K a e) = m'
  generalize dot K a a = m
  generalize dot K e e = E
  intro hU hU'
  have f : K.mul (K.mul U U') (K.add (K.mul (K.add (K.mul U m) (K.neg (K.mul U' m'))) (K.add (K.mul U m) (K.neg (K.mul U' m')))) (K.neg E)) =
      K.add (K.mul (K.mul U U') (K.neg E)) (K.add (K.add (K.mul (K.mul (K.mul U U) m) (K.mul (K.mul U U') m)) (K.mul (K.mul (K.mul U' U') m') (K.mul (K.mul U U') m')))
        (K.neg (K.mul (tw K) (K.mul (K.mul (K.mul U U) m) (K.mul (K.mul U' U') m'))))) := by
    unfold tw
    lib_ring
  rw [f, hU, hU']
  unfold tw
  lib_ring

variable (q hf L : R) (h1 : O.le K.zero K.one) (U0 : O.le K.zero U) (U0' : O.le K.zero U') (q0 : O.le K.zero q) (hh : K.mul (tw K) hf = K.one) (hf0 : O.le K.zero hf)
  (hq : K.mul q (K.add K.one (dot K (sc K U a) (sc K U' (TwFrame.add K a e)))) = K.one) (hy : O.le (K.mul (K.mul U U') (dot K e e)) (tw K))

include hU hU' U0 U0' q0 hh hf0 hq hy in
/-- **the factor of the reflection** -/
theorem qb : O.le (K.mul (fo K) q) (K.add (tw K) (K.mul (K.mul U U') (dot K e e))) := by
  have n := nn2 K a e U U' hU hU'
  have E0 : O.le K.zero (dot K e e) := nn_add K O _ _ (TwistGap.sq0 K O e.1) (nn_add K O _ _ (TwistGap.sq0 K O e.2.1) (TwistGap.sq0 K O e.2.2))
  have z0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0') (TwistGap.sq0 K O (K.add (K.mul U (dot K a a)) (K.neg (K.mul U' (dot K (TwFrame.add K a e) (TwFrame.add K a e))))))
  have y0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0') E0
  revert n hq z0 y0 hy
  generalize dot K (sc K U a) (sc K U' (TwFrame.add K a e)) = v
  generalize K.mul (K.add (K.mul U (dot K a a)) (K.neg (K.mul U' (dot K (TwFrame.add K a e) (TwFrame.add K a e))))) (K.add (K.mul U (dot K a a)) (K.neg (K.mul U' (dot K (TwFrame.add K a e) (TwFrame.add K a e))))) = d
  generalize dot K e e = E
  generalize K.mul U U' = g
  intro hq hy n z0 y0
  have v2 : O.le K.zero (K.mul (tw K) v) := by
    rw [n]
    exact O.le_trans _ _ _ (nn_add K O _ _ (to_sub K O _ _ hy) z0) (R2aAbs.leq K O _ _ (by lib_ring))
  have q1 : O.le q K.one := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ hf0 (O.mul_nonneg _ _ q0 v2)) ?_
    have f : K.mul hf (K.mul q (K.mul (tw K) v)) = K.mul (K.mul (tw K) hf) (K.add (K.mul q (K.add K.one v)) (K.neg q)) := by
      generalize tw K = t
      lib_ring
    rw [f, hh, hq]
    lib_ring
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ y0 (to_sub K O _ _ q1)) (O.mul_nonneg _ _ q0 z0)) ?_
  have f : K.mul q (K.mul g d) = K.add (K.mul q (K.mul (tw K) v)) (K.add (K.neg (K.mul (tw K) q)) (K.mul q (K.mul g E))) := by
    rw [n]
    generalize tw K = t
    lib_ring
  have f2 : K.mul q (K.mul (tw K) v) = K.add (K.mul (tw K) (K.mul q (K.add K.one v))) (K.neg (K.mul (tw K) q)) := by
    generalize tw K = t
    lib_ring
  rw [f, f2, hq]
  unfold fo
  generalize tw K = t
  lib_ring

/-- the defect of the coefficient -/
def Xd (y : R) : R := K.add (K.mul (K.add (tw K) y) (K.mul (K.add K.one (K.mul L U')) (K.add K.one (K.mul L U')))) (K.neg (tw K))

include h1 hU hU' U0 U0' q0 hh hf0 hq hy in
/-- **the coefficient of the gain** -/
theorem coef (hi : O.le U' (K.add U (K.mul L (K.mul U U')))) :
    O.le (K.add (K.mul (tw K) (K.mul (K.add K.one (tw K)) (K.mul U U))) (K.neg (K.mul (K.mul U U) (Xd K U' L (K.mul (K.mul U U') (dot K e e))))))
      (K.mul (tw K) (K.add (K.mul (fo K) (K.mul U U)) (K.neg (K.mul (tw K) (K.mul q (K.mul U' U')))))) := by
  have b := qb K O a e U U' hU hU' q hf U0 U0' q0 hh hf0 hq hy
  have E0 : O.le K.zero (dot K e e) := nn_add K O _ _ (TwistGap.sq0 K O e.1) (nn_add K O _ _ (TwistGap.sq0 K O e.2.1) (TwistGap.sq0 K O e.2.2))
  have y0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0') E0
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have s := mul2 K O _ _ _ _ U0' U0' hi hi
  have c := nn_add K O _ _ (O.mul_nonneg _ _ (nn_add K O _ _ t0 y0) (to_sub K O _ _ s)) (O.mul_nonneg _ _ (TwistGap.sq0 K O U') (to_sub K O _ _ b))
  refine of_cert K O _ _ _ c ?_
  unfold Xd
  generalize K.mul (K.mul U U') (dot K e e) = y
  unfold fo tw
  lib_ring

end TwCoef
#print axioms TwCoef.dot_sc
#print axioms TwCoef.fn
#print axioms TwCoef.split
#print axioms TwCoef.sm
#print axioms TwCoef.nn2
#print axioms TwCoef.qb
#print axioms TwCoef.coef
