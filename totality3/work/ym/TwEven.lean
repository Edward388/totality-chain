/-
  ym/TwEven — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 73): couplings which change sign under a symmetry
  only raise an integral of an exponential.
  I is an integral on functions on X: additive, monotone, and unchanged under a map τ of X; E has the rules of the exponential function.
    ch       E(a) + E(−a) ≥ 2
    odd      **I(E(q)) ≤ I(E(q + c))** when q is unchanged and c changes its sign under τ
    jen      **I(w V) ≥ m I(w) gives I(w E(V)) ≥ E(m) I(w)**, w ≥ 0
    both     odd and jen together: a coupling c + V, c odd, V even with mean at least m, costs at most the factor E(m)
    prod     **two families of variables with a coupling which is odd in the second: I J E(q_1 + q_2 + c) ≥ I(E(q_1)) J(E(q_2))**
  Consequences for the lower bound of the kernel: two coupled polarisations, on an open or on a closed chain, have at least the product of the integrals of
  the two, without determinants; and of the couplings of the fluctuation of ym/TwBrid to the modes only those even in the modes remain, through their mean.
  That mean is not bounded here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwLoop

namespace TwEven

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))

include E1 in
theorem ch (a : R) : O.le (tw K) (K.add (E a) (E (K.neg a))) := by
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (E1 a)) (to_sub K O _ _ (E1 (K.neg a)))) ?_
  generalize E a = x
  generalize E (K.neg a) = y
  unfold tw
  lib_ring

/-- an integral: additive, monotone, homogeneous -/
structure Itg (X : Type) (I : (X → R) → R) : Prop where
  ad : ∀ f g, I (fun x => K.add (f x) (g x)) = K.add (I f) (I g)
  mo : ∀ f g, (∀ x, O.le (f x) (g x)) → O.le (I f) (I g)
  ml : ∀ c f, I (fun x => K.mul c (f x)) = K.mul c (I f)

section
variable {X : Type} {I : (X → R) → R} (hI : Itg K O X I)

include Ea E1 En hI in
/-- **an odd coupling raises the integral** -/
theorem odd (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (q c : X → R) (hq : ∀ x, q (τ x) = q x) (hc : ∀ x, c (τ x) = K.neg (c x)) (half : R)
    (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) : O.le (I (fun x => E (q x))) (I (fun x => E (K.add (q x) (c x)))) := by
  have a : O.le (I (fun x => K.mul (tw K) (E (q x)))) (I (fun x => K.add (E (K.add (q x) (c x))) (E (K.add (q (τ x)) (c (τ x)))))) := hI.mo _ _ (fun x => by
    rw [hq, hc, Ea, Ea]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (En (q x)) (to_sub K O _ _ (ch K O E E1 (c x)))) ?_
    generalize E (q x) = u
    generalize E (c x) = v
    generalize E (K.neg (c x)) = v'
    generalize tw K = t
    lib_ring)
  rw [hI.ml, hI.ad, inv (fun x => E (K.add (q x) (c x)))] at a
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ a)) ?_
  generalize I (fun x => E (K.add (q x) (c x))) = u
  generalize I (fun x => E (q x)) = v
  have e : K.mul half (K.add (K.add u u) (K.neg (K.mul (tw K) v))) = K.mul (K.mul (tw K) half) (K.add u (K.neg v)) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

include Ea E1 En hI in
/-- **the inequality of Jensen for a weight** -/
theorem jen (w V : X → R) (w0 : ∀ x, O.le K.zero (w x)) (m : R) (hm : O.le (K.mul m (I w)) (I (fun x => K.mul (w x) (V x)))) :
    O.le (K.mul (E m) (I w)) (I (fun x => K.mul (w x) (E (V x)))) := by
  have a : O.le (I (fun x => K.add (K.mul (K.mul (E m) (K.add K.one (K.neg m))) (w x)) (K.mul (E m) (K.mul (w x) (V x))))) (I (fun x => K.mul (w x) (E (V x)))) := hI.mo _ _ (fun x => by
    have e : V x = K.add m (K.add (V x) (K.neg m)) := by lib_ring
    have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (En m)) (to_sub K O _ _ (E1 (K.add (V x) (K.neg m))))
    have g : E (V x) = K.mul (E m) (E (K.add (V x) (K.neg m))) := (congrArg E e).trans (Ea _ _)
    rw [g]
    refine of_cert K O _ _ _ p ?_
    generalize E (K.add (V x) (K.neg m)) = u
    generalize E m = v
    lib_ring)
  rw [hI.ad, hI.ml, hI.ml] at a
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (En m) (to_sub K O _ _ hm)) ?_) a
  generalize I (fun x => K.mul (w x) (V x)) = u
  generalize I w = v
  generalize E m = z
  lib_ring

include Ea E1 En hI in
/-- **an odd and an even coupling** -/
theorem both (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (q c V : X → R) (hq : ∀ x, q (τ x) = q x) (hc : ∀ x, c (τ x) = K.neg (c x)) (hV : ∀ x, V (τ x) = V x) (half : R)
    (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (m : R) (hm : O.le (K.mul m (I (fun x => E (q x)))) (I (fun x => K.mul (E (q x)) (V x)))) :
    O.le (K.mul (E m) (I (fun x => E (q x)))) (I (fun x => E (K.add (K.add (q x) (V x)) (c x)))) := by
  have a := jen K O E Ea E1 En hI (fun x => E (q x)) V (fun x => En (q x)) m hm
  have b := odd K O E Ea E1 En hI τ inv (fun x => K.add (q x) (V x)) c (fun x => by
    show K.add (q (τ x)) (V (τ x)) = K.add (q x) (V x)
    rw [hq, hV]) hc half h0 hh
  exact O.le_trans _ _ _ a (O.le_trans _ _ _ (hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (Ea (q x) (V x)).symm)) b)
end

include Ea E1 En in
/-- **two families of variables** -/
theorem prod {X Y : Type} {I : (X → R) → R} {J : (Y → R) → R} (hI : Itg K O X I) (hJ : Itg K O Y J) (τ : Y → Y) (inv : ∀ f : Y → R, J (fun y => f (τ y)) = J f)
    (q1 : X → R) (q2 : Y → R) (c : X → Y → R) (hq : ∀ y, q2 (τ y) = q2 y) (hc : ∀ x y, c x (τ y) = K.neg (c x y)) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) :
    O.le (K.mul (I (fun x => E (q1 x))) (J (fun y => E (q2 y)))) (I (fun x => J (fun y => E (K.add (K.add (q1 x) (q2 y)) (c x y))))) := by
  have a : ∀ x, O.le (K.mul (J (fun y => E (q2 y))) (E (q1 x))) (J (fun y => E (K.add (K.add (q1 x) (q2 y)) (c x y)))) := fun x => by
    have b := odd K O E Ea E1 En hJ τ inv (fun y => K.add (q1 x) (q2 y)) (c x) (fun y => by
      show K.add (q1 x) (q2 (τ y)) = K.add (q1 x) (q2 y)
      rw [hq]) (hc x) half h0 hh
    refine O.le_trans _ _ _ ?_ b
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ((K.mul_comm _ _).trans (hJ.ml (E (q1 x)) (fun y => E (q2 y))).symm)) (hJ.mo _ _ (fun y => R2aAbs.leq K O _ _ (Ea _ _).symm))
  have d := hI.mo _ _ a
  rw [hI.ml] at d
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) d

end TwEven
#print axioms TwEven.ch
#print axioms TwEven.odd
#print axioms TwEven.jen
#print axioms TwEven.both
#print axioms TwEven.prod
