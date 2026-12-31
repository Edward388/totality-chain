/-
  ym/TwSecd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 74): a shifted integral is bounded below by the second
  difference of the exponent.
  f is the fluctuation of ym/TwBrid, w its weight, unchanged under τ (the change of sign of f), l_0(f), l_1(f), l_2(f) the logarithms of the integrals over
  the other modes for the backgrounds f, b + f and b − f, with l_1(τ f) = l_2(f): changing the sign of the whole background changes nothing.
    cv       2 E(c) ≤ E(c + d) + E(c − d)
    SecDiff  the statement: l_1(f) + l_2(f) ≥ 2 l_0(f) + 2 m for all f
    shift    **SecDiff gives I(w E(l_1)) ≥ E(m) I(w E(l_0))**
    quad     for l(x) = c |x|² the second difference is 2 c |b|² for every f
  So the kernel between two distant points is compared with the kernel at one point through a second difference in the direction of the slow background b
  only.  The fluctuation f need not be slow, and its own part cancels: for a quadratic l nothing is left of it.  SecDiff for the logarithm of the integral
  over the modes, at a fluctuation f which is not slow, is a HYPOTHESIS here and OPEN; ym/TwSign gives the corresponding bound at f = 0 only, under its
  hypotheses.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwEven

namespace TwSecd

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg ch)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))

include Ea E1 En in
theorem cv (c d : R) : O.le (K.mul (tw K) (E c)) (K.add (E (K.add c d)) (E (K.add c (K.neg d)))) := by
  rw [Ea, Ea]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (En c) (to_sub K O _ _ (ch K O E E1 d))) ?_
  generalize E c = u
  generalize E d = v
  generalize E (K.neg d) = v'
  generalize tw K = t
  lib_ring

/-- **the second difference of the exponent** -/
def SecDiff {X : Type} (l0 l1 l2 : X → R) (m : R) : Prop := ∀ f, O.le (K.add (K.mul (tw K) (l0 f)) (K.mul (tw K) m)) (K.add (l1 f) (l2 f))

include Ea E1 En in
/-- **the shifted integral** -/
theorem shift {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (w l0 l1 l2 : X → R) (w0 : ∀ x, O.le K.zero (w x))
    (hw : ∀ x, w (τ x) = w x) (hl : ∀ x, l1 (τ x) = l2 x) (m half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (h : SecDiff K O l0 l1 l2 m) :
    O.le (K.mul (E m) (I (fun x => K.mul (w x) (E (l0 x))))) (I (fun x => K.mul (w x) (E (l1 x)))) := by
  have a : O.le (I (fun x => K.mul (K.mul (tw K) (E m)) (K.mul (w x) (E (l0 x))))) (I (fun x => K.add (K.mul (w x) (E (l1 x))) (K.mul (w (τ x)) (E (l1 (τ x)))))) := hI.mo _ _ (fun x => by
    rw [hw, hl]
    have t0 : ∀ z : R, K.mul half (K.mul (tw K) z) = z := fun z => by
      have e : K.mul half (K.mul (tw K) z) = K.mul (K.mul (tw K) half) z := by
        generalize tw K = t
        lib_ring
      rw [e, hh]
      exact K.one_mul z
    have s1 : l1 x = K.add (K.mul half (K.add (l1 x) (l2 x))) (K.mul half (K.add (l1 x) (K.neg (l2 x)))) := by
      refine (t0 (l1 x)).symm.trans ?_
      unfold tw
      lib_ring
    have s2 : l2 x = K.add (K.mul half (K.add (l1 x) (l2 x))) (K.neg (K.mul half (K.add (l1 x) (K.neg (l2 x))))) := by
      refine (t0 (l2 x)).symm.trans ?_
      unfold tw
      lib_ring
    have c := cv K O E Ea E1 En (K.mul half (K.add (l1 x) (l2 x))) (K.mul half (K.add (l1 x) (K.neg (l2 x))))
    rw [← s1, ← s2] at c
    have g : O.le (K.add (l0 x) m) (K.mul half (K.add (l1 x) (l2 x))) := by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ (h x))) ?_
      have e : K.mul half (K.add (K.add (l1 x) (l2 x)) (K.neg (K.add (K.mul (tw K) (l0 x)) (K.mul (tw K) m)))) =
          K.add (K.mul half (K.add (l1 x) (l2 x))) (K.neg (K.mul half (K.mul (tw K) (K.add (l0 x) m)))) := by
        generalize tw K = t
        lib_ring
      rw [e, t0]
    have g' := TwEnds.mon K O E Ea E1 En _ _ g
    rw [Ea] at g'
    have t2 : O.le K.zero (tw K) := by
      have o1 : O.le K.zero K.one := O.le_trans _ _ _ (TwistGap.sq0 K O K.one) (R2aAbs.leq K O _ _ (K.one_mul _))
      exact nn_add K O _ _ o1 o1
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ c)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) t2) (to_sub K O _ _ g'))) ?_
    generalize E (K.mul half (K.add (l1 x) (l2 x))) = z
    generalize E (l1 x) = z1
    generalize E (l2 x) = z2
    generalize E (l0 x) = z0
    generalize E m = z3
    generalize tw K = t
    lib_ring)
  rw [hI.ml, hI.ad, inv (fun x => K.mul (w x) (E (l1 x)))] at a
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ a)) ?_
  generalize I (fun x => K.mul (w x) (E (l1 x))) = u
  generalize I (fun x => K.mul (w x) (E (l0 x))) = v
  generalize E m = z
  have e : K.mul half (K.add (K.add u u) (K.neg (K.mul (K.mul (tw K) z) v))) = K.mul (K.mul (tw K) half) (K.add u (K.neg (K.mul z v))) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

/-- **a quadratic exponent** -/
theorem quad (c b1 b2 b3 f1 f2 f3 : R) :
    K.add (K.mul c (TwAng.sq3 K (K.add b1 f1) (K.add b2 f2) (K.add b3 f3))) (K.mul c (TwAng.sq3 K (K.add b1 (K.neg f1)) (K.add b2 (K.neg f2)) (K.add b3 (K.neg f3)))) =
      K.add (K.mul (tw K) (K.mul c (TwAng.sq3 K f1 f2 f3))) (K.mul (tw K) (K.mul c (TwAng.sq3 K b1 b2 b3))) := by
  unfold TwAng.sq3 tw
  lib_ring

end TwSecd
#print axioms TwSecd.cv
#print axioms TwSecd.shift
#print axioms TwSecd.quad
