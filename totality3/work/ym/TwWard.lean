/-
  ym/TwWard — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 89): the identity of Ward, and what of a shift of the
  background is not a change of the variables.
  T is a change of the variables with the logarithm l of its density (ym/TwMove.Chg), T' a second one, for instance the inverse; the change of the exponent q
  under T is p(x) = q(T x) + l(x) − q(x), and p' under T'.
    ward     **I(E(q) (E(p) + E(p'))) = 2 I(E(q))**: exact, for every q
    zero     so the mean of s + u − u², s = (p + p')/2, u = ((p − p')/2)²/2, is at most 0: the terms of second order and the squares of those of first
             order cancel up to terms of higher order, for every change of the variables
    rest     **if q_1(x) = q_0(T x) + l(x) + ρ(T x), then I(E(q_1)) = I(E(q_0 + ρ))**: the part of a shift which is a change of the variables drops out
    low      hence I(E(q_1)) ≥ E(−a) I(E(q_0)) when the mean of ρ with the weight E(q_0) is at least −a
  Numerics (cert/clay/second_order_l2.py): at the order 1/beta the parts of the second difference grow like the square of the side of the box, and their sum
  does not; this is the cancellation which the identity describes for gauge transformations.  A shift of the background on a torus is a gauge transformation
  only up to its winding, so a rest ρ stays; its bound for the box is OPEN.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwKeep

namespace TwWard

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)
open TwPara (sc cc uu lw)
open TwMove (mq Chg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

/-- the change of the exponent -/
def pch {X : Type} (T : X → X) (l q : X → R) (x : X) : R := K.add (mq K T l q x) (K.neg (q x))

include Ea in
/-- **the identity of Ward** -/
theorem ward {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q : X → R) (T T' : X → X) (l l' : X → R) (c : Chg K E I T l) (c' : Chg K E I T' l') :
    I (fun x => K.mul (E (q x)) (K.add (E (pch K T l q x)) (E (pch K T' l' q x)))) = K.mul (tw K) (I (fun x => E (q x))) := by
  have a : ∀ (T : X → X) (l : X → R) (x : X), K.mul (E (q x)) (E (pch K T l q x)) = E (mq K T l q x) := fun T l x => by
    rw [← Ea]
    refine congrArg E ?_
    unfold pch
    generalize mq K T l q x = m
    lib_ring
  have b : ∀ x, K.mul (E (q x)) (K.add (E (pch K T l q x)) (E (pch K T' l' q x))) = K.add (E (mq K T l q x)) (E (mq K T' l' q x)) := fun x => by
    rw [← a T l x, ← a T' l' x]
    generalize E (pch K T l q x) = y
    generalize E (pch K T' l' q x) = z
    lib_ring
  rw [TwHops.cg K O hI _ _ b, hI.ad, c q, c' q]
  unfold tw
  lib_ring

include Ea E0 E1 En E2 in
/-- **the means cancel** -/
theorem zero {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (half : R) (q : X → R) (T T' : X → X) (l l' : X → R) (c : Chg K E I T l) (c' : Chg K E I T' l')
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) :
    O.le (I (fun x => K.mul (E (q x)) (K.add (sc K half q (mq K T l q) (mq K T' l' q) x) (lw K (uu K half (mq K T l q) (mq K T' l' q) x))))) K.zero := by
  have a : ∀ x, O.le (K.add (K.mul (tw K) (E (q x))) (K.mul (tw K) (K.mul (E (q x)) (K.add (sc K half q (mq K T l q) (mq K T' l' q) x) (lw K (uu K half (mq K T l q) (mq K T' l' q) x))))))
      (K.add (E (mq K T l q x)) (E (mq K T' l' q x))) := fun x => by
    have p := TwPara.pt K O E Ea E0 E1 En E2 half q (mq K T l q) (mq K T' l' q) h1 h0 hh x
    have e := E1 (K.add (sc K half q (mq K T l q) (mq K T' l' q) x) (lw K (uu K half (mq K T l q) (mq K T' l' q) x)))
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) (En (q x))) (to_sub K O _ _ e)) ?_) p
    generalize K.add (sc K half q (mq K T l q) (mq K T' l' q) x) (lw K (uu K half (mq K T l q) (mq K T' l' q) x)) = y
    generalize E (q x) = z
    unfold tw
    lib_ring
  have b := hI.mo _ _ a
  rw [hI.ad, hI.ad, hI.ml, hI.ml, c q, c' q] at b
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ b)) ?_
  generalize I (fun x => K.mul (E (q x)) (K.add (sc K half q (mq K T l q) (mq K T' l' q) x) (lw K (uu K half (mq K T l q) (mq K T' l' q) x)))) = y
  generalize I (fun x => E (q x)) = z
  have e : K.mul half (K.add (K.add z z) (K.neg (K.add (K.mul (tw K) z) (K.mul (tw K) y)))) = K.neg (K.mul (K.mul (tw K) half) y) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

/-- **the part which is a change of the variables drops out** -/
theorem rest {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q0 q1 ρ : X → R) (T : X → X) (l : X → R) (c : Chg K E I T l)
    (h : ∀ x, q1 x = K.add (mq K T l q0 x) (ρ (T x))) : I (fun x => E (q1 x)) = I (fun x => E (K.add (q0 x) (ρ x))) := by
  refine (TwHops.cg K O hI _ _ (fun x => congrArg E ?_)).trans (c (fun x => K.add (q0 x) (ρ x)))
  rw [h x]
  show K.add (K.add (q0 (T x)) (l x)) (ρ (T x)) = K.add (K.add (q0 (T x)) (ρ (T x))) (l x)
  lib_ring

include Ea E1 En in
/-- **the bound through the rest** -/
theorem low {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q0 q1 ρ : X → R) (T : X → X) (l : X → R) (c : Chg K E I T l)
    (h : ∀ x, q1 x = K.add (mq K T l q0 x) (ρ (T x))) (a : R) (ha : TwLeft.MeanLeft K O E I q0 ρ a) :
    O.le (K.mul (E (K.neg a)) (I (fun x => E (q0 x)))) (I (fun x => E (q1 x))) := by
  rw [rest K O E hI q0 q1 ρ T l c h]
  refine O.le_trans _ _ _ (TwEven.jen K O E Ea E1 En hI (fun x => E (q0 x)) ρ (fun x => En _) (K.neg a) ha) ?_
  exact hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (Ea _ _).symm)

end TwWard
#print axioms TwWard.ward
#print axioms TwWard.zero
#print axioms TwWard.rest
#print axioms TwWard.low
