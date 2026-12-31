/-
  ym/TwMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 79): the variables of integration move with the
  background.
  T is a change of the variables with the logarithm l of its density: I(E(f(T x) + l(x))) = I(E(f(x))) for every f.  The moved exponent for q is
  q(T x) + l(x).
    mv       the integral of the moved exponent is that of q
    para     **ym/TwPara.para with moved exponents**: the background b with T_1, the background −b with T_2, and T_2, l_2 the images of T_1, l_1 under τ
    dbl      **ym/TwHops.dbl with moved exponents**: no symmetry is needed; T_1 for the step forward and T_2 for the step back
    exact    if the moved exponent is q_0 plus a constant r, then I(E(q_1)) = E(r) I(E(q_0)): for a Gaussian integral moved by its own linear map nothing
             is left but the ratio of the determinants
  So the terms of first and second order which grow with the box and cancel only in the sum may be removed before the means are taken, by a good T.
  The choice of T for the action of the box, and the bounds of the means which are left, are OPEN.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwHops

namespace TwMove

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)
open TwPara (ParaMean)
open TwHops (I2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

/-- the moved exponent -/
def mq {X : Type} (T : X → X) (l q : X → R) (x : X) : R := K.add (q (T x)) (l x)
/-- a change of the variables with its density -/
def Chg {X : Type} (I : (X → R) → R) (T : X → X) (l : X → R) : Prop := ∀ f : X → R, I (fun x => E (mq K T l f x)) = I (fun x => E (f x))

theorem mv {X : Type} {I : (X → R) → R} (T : X → X) (l q : X → R) (h : Chg K E I T l) : I (fun x => E (mq K T l q x)) = I (fun x => E (q x)) := h q

include Ea E0 E1 En E2 in
/-- **the shifted integral with moved variables** -/
theorem para {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (half : R) (q0 q1 q2 : X → R) (T1 T2 : X → X) (l1 l2 : X → R) (c1 : Chg K E I T1 l1)
    (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (hq : ∀ x, q1 (τ x) = q2 x) (hT : ∀ x, T1 (τ x) = τ (T2 x)) (hl : ∀ x, l1 (τ x) = l2 x) (m : R)
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (h : ParaMean K O E half q0 (mq K T1 l1 q1) (mq K T2 l2 q2) I m) :
    O.le (K.mul (E m) (I (fun x => E (q0 x)))) (I (fun x => E (q1 x))) := by
  have a := TwPara.para K O E Ea E0 E1 En E2 half q0 (mq K T1 l1 q1) (mq K T2 l2 q2) hI τ inv (fun x => by
    show K.add (q1 (T1 (τ x))) (l1 (τ x)) = K.add (q2 (T2 x)) (l2 x)
    rw [hT, hq, hl]) m h1 h0 hh h
  exact O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (c1 q1))

include Ea E0 E1 En E2 in
/-- **two copies with moved variables** -/
theorem dbl {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (fub : ∀ F : X × X → R, I2 I (fun z => F (z.2, z.1)) = I2 I F) (half : R) (q0 q1 q2 : X → R)
    (T1 T2 : X → X) (l1 l2 : X → R) (c1 : Chg K E I T1 l1) (c2 : Chg K E I T2 l2) (m : R) (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
    (h : ParaMean K O E half (fun z : X × X => K.add (q0 z.1) (q0 z.2)) (fun z => K.add (mq K T1 l1 q1 z.1) (mq K T2 l2 q2 z.2))
      (fun z => K.add (mq K T1 l1 q1 z.2) (mq K T2 l2 q2 z.1)) (I2 I) m) :
    O.le (K.mul (E m) (K.mul (I (fun x => E (q0 x))) (I (fun x => E (q0 x))))) (K.mul (I (fun x => E (q1 x))) (I (fun x => E (q2 x)))) := by
  have a := TwHops.dbl K O E Ea E0 E1 En E2 hI fub half q0 (mq K T1 l1 q1) (mq K T2 l2 q2) m h1 h0 hh h
  rw [c1 q1, c2 q2] at a
  exact a

include Ea in
/-- **a map which moves one exponent into the other** -/
theorem exact {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q0 q1 : X → R) (T : X → X) (l : X → R) (c : Chg K E I T l) (r : R)
    (h : ∀ x, mq K T l q1 x = K.add r (q0 x)) : I (fun x => E (q1 x)) = K.mul (E r) (I (fun x => E (q0 x))) :=
  (c q1).symm.trans ((TwHops.cg K O hI _ _ (fun x => (congrArg E (h x)).trans (Ea r (q0 x)))).trans (hI.ml _ _))

end TwMove
#print axioms TwMove.mv
#print axioms TwMove.para
#print axioms TwMove.dbl
#print axioms TwMove.exact
