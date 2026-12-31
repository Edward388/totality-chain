/-
  ym/TwAvgd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 75): the shifted integral with the mean of the
  second difference.
  Notations of ym/TwSecd; s(f) = (l_1(f) + l_2(f))/2 − l_0(f) is half the second difference.
    MeanDiff the statement: the mean of s with the weight w E(l_0) is at least m
    pw       a pointwise bound (ym/TwSecd.SecDiff) gives MeanDiff
    shift    **MeanDiff gives I(w E(l_1)) ≥ E(m) I(w E(l_0))**
    split    for s = s_1 + s_2 the bounds of the two means add up
  So only the mean of the second difference is needed, with the weight of the kernel at one point; large fluctuations may violate the pointwise bound as
  long as their share in the mean is controlled (split).  MeanDiff for the logarithm of the integral over the modes is a HYPOTHESIS here and OPEN.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwSecd

namespace TwAvgd

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))

/-- half the second difference -/
def sd {X : Type} (half : R) (l0 l1 l2 : X → R) (x : X) : R := K.add (K.mul half (K.add (l1 x) (l2 x))) (K.neg (l0 x))

/-- **the mean of the second difference** -/
def MeanDiff {X : Type} (I : (X → R) → R) (w s : X → R) (m : R) : Prop := O.le (K.mul m (I w)) (I (fun x => K.mul (w x) (s x)))

theorem hz (half z : R) (hh : K.mul (tw K) half = K.one) : K.mul half (K.mul (tw K) z) = z := by
  have e : K.mul half (K.mul (tw K) z) = K.mul (K.mul (tw K) half) z := by
    generalize tw K = t
    lib_ring
  rw [e, hh]
  exact K.one_mul z

theorem pw {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (w l0 l1 l2 : X → R) (w0 : ∀ x, O.le K.zero (w x)) (m half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
    (h : TwSecd.SecDiff K O l0 l1 l2 m) : MeanDiff K O I w (sd K half l0 l1 l2) m := by
  unfold MeanDiff
  rw [← hI.ml]
  refine hI.mo _ _ (fun x => ?_)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) h0) (to_sub K O _ _ (h x))) ?_
  have e : K.mul (K.mul (w x) half) (K.add (K.add (l1 x) (l2 x)) (K.neg (K.add (K.mul (tw K) (l0 x)) (K.mul (tw K) m)))) =
      K.mul (w x) (K.add (K.mul half (K.add (l1 x) (l2 x))) (K.neg (K.mul half (K.mul (tw K) (K.add (l0 x) m))))) := by
    generalize tw K = t
    lib_ring
  rw [e, hz K half _ hh]
  unfold sd
  lib_ring

include Ea E1 En in
/-- **the shifted integral, with the mean** -/
theorem shift {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (w l0 l1 l2 : X → R) (w0 : ∀ x, O.le K.zero (w x))
    (hw : ∀ x, w (τ x) = w x) (hl : ∀ x, l1 (τ x) = l2 x) (m half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
    (h : MeanDiff K O I (fun x => K.mul (w x) (E (l0 x))) (sd K half l0 l1 l2) m) :
    O.le (K.mul (E m) (I (fun x => K.mul (w x) (E (l0 x))))) (I (fun x => K.mul (w x) (E (l1 x)))) := by
  have a := TwEven.jen K O E Ea E1 En hI (fun x => K.mul (w x) (E (l0 x))) (sd K half l0 l1 l2) (fun x => O.mul_nonneg _ _ (w0 x) (En _)) m h
  refine O.le_trans _ _ _ a ?_
  have b : O.le (I (fun x => K.mul (tw K) (K.mul (K.mul (w x) (E (l0 x))) (E (sd K half l0 l1 l2 x))))) (I (fun x => K.add (K.mul (w x) (E (l1 x))) (K.mul (w (τ x)) (E (l1 (τ x)))))) := hI.mo _ _ (fun x => by
    rw [hw, hl]
    have s1 : l1 x = K.add (K.mul half (K.add (l1 x) (l2 x))) (K.mul half (K.add (l1 x) (K.neg (l2 x)))) := by
      refine (hz K half (l1 x) hh).symm.trans ?_
      unfold tw
      lib_ring
    have s2 : l2 x = K.add (K.mul half (K.add (l1 x) (l2 x))) (K.neg (K.mul half (K.add (l1 x) (K.neg (l2 x))))) := by
      refine (hz K half (l2 x) hh).symm.trans ?_
      unfold tw
      lib_ring
    have c := TwSecd.cv K O E Ea E1 En (K.mul half (K.add (l1 x) (l2 x))) (K.mul half (K.add (l1 x) (K.neg (l2 x))))
    rw [← s1, ← s2] at c
    have g : E (K.mul half (K.add (l1 x) (l2 x))) = K.mul (E (l0 x)) (E (sd K half l0 l1 l2 x)) := by
      rw [← Ea]
      refine congrArg E ?_
      unfold sd
      lib_ring
    rw [g] at c
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ c)) ?_
    generalize E (sd K half l0 l1 l2 x) = z
    generalize E (l1 x) = z1
    generalize E (l2 x) = z2
    generalize E (l0 x) = z0
    generalize tw K = t
    lib_ring)
  rw [hI.ml, hI.ad, inv (fun x => K.mul (w x) (E (l1 x)))] at b
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ b)) ?_
  generalize I (fun x => K.mul (w x) (E (l1 x))) = u
  generalize I (fun x => K.mul (K.mul (w x) (E (l0 x))) (E (sd K half l0 l1 l2 x))) = v
  have e : K.mul half (K.add (K.add u u) (K.neg (K.mul (tw K) v))) = K.mul (K.mul (tw K) half) (K.add u (K.neg v)) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

/-- **two parts of the mean** -/
theorem split {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (w s1 s2 s : X → R) (m1 m2 : R) (w0 : ∀ x, O.le K.zero (w x)) (hs : ∀ x, O.le (K.add (s1 x) (s2 x)) (s x))
    (a1 : MeanDiff K O I w s1 m1) (a2 : MeanDiff K O I w s2 m2) : MeanDiff K O I w s (K.add m1 m2) := by
  have b : O.le (I (fun x => K.add (K.mul (w x) (s1 x)) (K.mul (w x) (s2 x)))) (I (fun x => K.mul (w x) (s x))) := hI.mo _ _ (fun x =>
    of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (hs x))) (by lib_ring))
  rw [hI.ad] at b
  refine O.le_trans _ _ _ (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.add_le_add _ _ _ _ a1 a2)) b
  generalize I w = z
  lib_ring

end TwAvgd
#print axioms TwAvgd.hz
#print axioms TwAvgd.pw
#print axioms TwAvgd.shift
#print axioms TwAvgd.split
