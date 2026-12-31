/-
  ym/TwOrig — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 67): the mode zero, for phases away from the centre.
  x is the vector of the chords of the mode k = 0 in the units of ym/TwUnit, V = 1/|x| ≤ v: the phases are at a distance 1/v from the centre.
    nt_lo    nt(e, x) ≥ −β |x|² |e|²
    five     V⁵ nt(e, x) ≥ −β V³ |e|²
    zero     **w ≤ −U⁵ nt + error gives w(0) ≤ ε D (β v³ + A_e)**, U = Λ V, when the error is at most ε D A_e and |e|² ≤ D
  This is the hypothesis on the mode zero of ym/TwSign.sgn with A = β v³ + A_e.  The bound is not uniform as the phases come near the centre; that region
  is a separate piece and is not treated here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwSign

namespace TwOrig

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (mul2)
open TwUnit (p5)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nt_lo (e1 e2 e3 α β x y z : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) :
    O.le (K.neg (K.mul β (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)))) (nt K e1 e2 e3 α β x y z) := by
  have c' : O.le K.zero (K.add (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)) (K.neg (ip K e1 e2 e3 x y z))) := O.le_trans _ _ _ (TwOrb.cs K O e1 e2 e3 x y z) (O.le_refl _)
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ a0 c') (O.mul_nonneg _ _ b0 c')) ?_
  unfold nt
  generalize ip K e1 e2 e3 x y z = p
  generalize K.mul (sq3 K x y z) (sq3 K e1 e2 e3) = m
  lib_ring

theorem five (e1 e2 e3 α β x y z V : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (V0 : O.le K.zero V) (hV : K.mul (K.mul V V) (sq3 K x y z) = K.one) :
    O.le (K.neg (K.mul β (K.mul (K.mul V (K.mul V V)) (sq3 K e1 e2 e3)))) (K.mul (p5 K V) (nt K e1 e2 e3 α β x y z)) := by
  have v2 := O.mul_nonneg _ _ V0 V0
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ V0 (O.mul_nonneg _ _ v2 v2)) (to_sub K O _ _ (nt_lo K O e1 e2 e3 α β x y z a0 b0))) ?_
  revert hV
  unfold p5
  generalize nt K e1 e2 e3 α β x y z = v
  generalize sq3 K x y z = m
  generalize sq3 K e1 e2 e3 = E
  intro hV
  have f : K.mul (K.mul V (K.mul (K.mul V V) (K.mul V V))) (K.add v (K.neg (K.neg (K.mul β (K.mul m E))))) =
      K.add (K.mul (K.mul V (K.mul (K.mul V V) (K.mul V V))) v) (K.mul (K.mul (K.mul V V) m) (K.mul β (K.mul (K.mul V (K.mul V V)) E))) := by lib_ring
  rw [f, hV]
  lib_ring

/-- **the mode zero** -/
theorem zero (e1 e2 e3 α β x y z V v Λ ε D Ae w Er : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (V0 : O.le K.zero V) (hV : K.mul (K.mul V V) (sq3 K x y z) = K.one)
    (hv : O.le V v) (hl : K.mul Λ ε = K.one) (ε0 : O.le K.zero ε) (hD : O.le (sq3 K e1 e2 e3) D) (hE : O.le Er (K.mul ε (K.mul D Ae)))
    (hw : O.le w (K.add (K.neg (K.mul (p5 K (K.mul Λ V)) (nt K (K.mul (K.mul ε ε) e1) (K.mul (K.mul ε ε) e2) (K.mul (K.mul ε ε) e3) α β (K.mul ε x) (K.mul ε y) (K.mul ε z)))) Er)) :
    O.le w (K.mul ε (K.mul D (K.add (K.mul β (K.mul v (K.mul v v))) Ae))) := by
  rw [TwUnit.unit K Λ ε V e1 e2 e3 x y z α β hl] at hw
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O e1) (nn_add K O _ _ (TwistGap.sq0 K O e2) (TwistGap.sq0 K O e3))
  have v2 := O.mul_nonneg _ _ V0 V0
  have c3 := mul2 K O _ _ _ _ V0 v2 hv (mul2 K O _ _ _ _ V0 V0 hv hv)
  have c := mul2 K O _ _ _ _ (O.mul_nonneg _ _ V0 v2) E0 c3 hD
  have f := five K O e1 e2 e3 α β x y z V a0 b0 V0 hV
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ hw) (to_sub K O _ _ hE))
    (O.mul_nonneg _ _ ε0 (nn_add K O _ _ (to_sub K O _ _ f) (O.mul_nonneg _ _ b0 (to_sub K O _ _ c))))) ?_
  generalize K.mul (p5 K V) (nt K e1 e2 e3 α β x y z) = p
  generalize sq3 K e1 e2 e3 = E
  lib_ring

end TwOrig
#print axioms TwOrig.nt_lo
#print axioms TwOrig.five
#print axioms TwOrig.zero
