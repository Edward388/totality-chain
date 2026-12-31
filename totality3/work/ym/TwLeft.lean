/-
  ym/TwLeft — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 87): what is left after the quadratic part has been
  moved.
  T is the change of the variables of ym/TwMove which carries the quadratic form for the background b into that for the background 0 (ym/TwTria, ym/TwPair),
  l the logarithm of its density.  Then the moved exponent for b is q_0 + r + v: r is a constant, half the logarithm of the ratio of the determinants, and
  v(x) = W_0(x) − W_b(T x) is the change of the terms W of higher order.
    MeanLeft the statement: the mean of v with the weight E(q_0) is at least −a
    left     **MeanLeft gives I(E(q_1)) ≥ E(r − a) I(E(q_0))**
    sym      the means of v for b and for −b are equal when a symmetry τ exchanges them
    half     so a bound for the sum v + v', a second difference in b, is enough: the terms of first order in b drop out
    add      for v = v_1 + v_2 the bounds add up
    quad     the case where the exponents are minus a form minus W, with the form carried and a constant density
  So the bound of the kernel is the product of the ratio of the determinants, for which there are the modules ym/TwPiv to ym/TwLoop, and of one mean of the
  terms of higher order.  MeanLeft for the action of the box is a HYPOTHESIS here and OPEN.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwDiag

namespace TwLeft

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)
open TwMove (mq Chg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))

/-- **the mean of what is left** -/
def MeanLeft {X : Type} (I : (X → R) → R) (q0 v : X → R) (a : R) : Prop :=
  O.le (K.mul (K.neg a) (I (fun x => E (q0 x)))) (I (fun x => K.mul (E (q0 x)) (v x)))

include Ea E1 En in
/-- **the shifted integral after the move** -/
theorem left {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q0 q1 v : X → R) (T : X → X) (l : X → R) (c : Chg K E I T l) (r a : R)
    (h : ∀ x, mq K T l q1 x = K.add r (K.add (q0 x) (v x))) (hv : MeanLeft K O E I q0 v a) :
    O.le (K.mul (E (K.add r (K.neg a))) (I (fun x => E (q0 x)))) (I (fun x => E (q1 x))) := by
  have j := TwEven.jen K O E Ea E1 En hI (fun x => E (q0 x)) v (fun x => En _) (K.neg a) hv
  have e : I (fun x => E (q1 x)) = K.mul (E r) (I (fun x => K.mul (E (q0 x)) (E (v x)))) :=
    (c q1).symm.trans ((TwHops.cg K O hI _ _ (fun x => (congrArg E (h x)).trans ((Ea _ _).trans (congrArg (K.mul (E r)) (Ea _ _))))).trans (hI.ml _ _))
  rw [e, Ea]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (En r) (to_sub K O _ _ j)) ?_
  generalize I (fun x => K.mul (E (q0 x)) (E (v x))) = y
  generalize I (fun x => E (q0 x)) = z
  generalize E (K.neg a) = w
  lib_ring

/-- **the two signs of the background have the same mean** -/
theorem sym {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (q0 v v' : X → R)
    (hq : ∀ x, q0 (τ x) = q0 x) (hv : ∀ x, v (τ x) = v' x) : I (fun x => K.mul (E (q0 x)) (v' x)) = I (fun x => K.mul (E (q0 x)) (v x)) :=
  (TwHops.cg K O hI _ _ (fun x => by rw [hq, hv])).trans (inv (fun x => K.mul (E (q0 x)) (v x)))

/-- **the second difference is enough** -/
theorem half {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (q0 v v' : X → R)
    (hq : ∀ x, q0 (τ x) = q0 x) (hv : ∀ x, v (τ x) = v' x) (a hf : R) (h0 : O.le K.zero hf) (hh : K.mul (tw K) hf = K.one)
    (h : MeanLeft K O E I q0 (fun x => K.add (v x) (v' x)) (K.mul (tw K) a)) : MeanLeft K O E I q0 v a := by
  unfold MeanLeft at h ⊢
  have e : I (fun x => K.mul (E (q0 x)) (K.add (v x) (v' x))) = K.add (I (fun x => K.mul (E (q0 x)) (v x))) (I (fun x => K.mul (E (q0 x)) (v' x))) :=
    (TwHops.cg K O hI _ _ (fun x => by lib_ring)).trans (hI.ad _ _)
  rw [e, sym K O E hI τ inv q0 v v' hq hv] at h
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ h)) ?_
  generalize I (fun x => K.mul (E (q0 x)) (v x)) = y
  generalize I (fun x => E (q0 x)) = z
  have g : K.mul hf (K.add (K.add y y) (K.neg (K.mul (K.neg (K.mul (tw K) a)) z))) = K.mul (K.mul (tw K) hf) (K.add y (K.neg (K.mul (K.neg a) z))) := by
    unfold tw
    lib_ring
  rw [g, hh]
  lib_ring

theorem add {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q0 v v1 v2 : X → R) (hv : ∀ x, v x = K.add (v1 x) (v2 x)) (a b : R)
    (ha : MeanLeft K O E I q0 v1 a) (hb : MeanLeft K O E I q0 v2 b) : MeanLeft K O E I q0 v (K.add a b) := by
  unfold MeanLeft at ha hb ⊢
  have e : I (fun x => K.mul (E (q0 x)) (v x)) = K.add (I (fun x => K.mul (E (q0 x)) (v1 x))) (I (fun x => K.mul (E (q0 x)) (v2 x))) :=
    (TwHops.cg K O hI _ _ (fun x => by
      rw [hv]
      lib_ring)).trans (hI.ad _ _)
  rw [e]
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.add_le_add _ _ _ _ ha hb)
  lib_ring

include Ea E1 En in
/-- **forms and terms of higher order** -/
theorem quad {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (Q0 Q1 W0 W1 : X → R) (T : X → X) (r a : R) (c : Chg K E I T (fun _ => r))
    (hQ : ∀ x, Q1 (T x) = Q0 x) (hv : MeanLeft K O E I (fun x => K.neg (K.add (Q0 x) (W0 x))) (fun x => K.add (W0 x) (K.neg (W1 (T x)))) a) :
    O.le (K.mul (E (K.add r (K.neg a))) (I (fun x => E (K.neg (K.add (Q0 x) (W0 x)))))) (I (fun x => E (K.neg (K.add (Q1 x) (W1 x))))) :=
  left K O E Ea E1 En hI (fun x => K.neg (K.add (Q0 x) (W0 x))) (fun x => K.neg (K.add (Q1 x) (W1 x))) (fun x => K.add (W0 x) (K.neg (W1 (T x)))) T (fun _ => r) c r a (fun x => by
    show K.add (K.neg (K.add (Q1 (T x)) (W1 (T x)))) r = K.add r (K.add (K.neg (K.add (Q0 x) (W0 x))) (K.add (W0 x) (K.neg (W1 (T x)))))
    rw [hQ]
    lib_ring) hv

end TwLeft
#print axioms TwLeft.left
#print axioms TwLeft.sym
#print axioms TwLeft.half
#print axioms TwLeft.add
#print axioms TwLeft.quad
