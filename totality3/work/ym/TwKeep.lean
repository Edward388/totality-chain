/-
  ym/TwKeep — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 88): one step of the background with the quadratic
  part moved and the squares of the terms of odd order kept.
  q_0 is the exponent for the background of the step j, q_1 and q_2 those for j + 1 and j − 1; T_1, T_2 move them to q_0 + r_1 + v_1 and q_0 + r_2 + v_2.
    fct      Z_1 = E(r_1) I(E(q_0 + v_1))
    hop      **Z_1 Z_2 ≥ E(r_1 + r_2) E(m) Z_0²** when the means of ym/TwPara for two copies hold with q_0 + v_1 and q_0 + v_2
    scv      for two copies the part of second order is half the sum of v_1 + v_2 over the copies
    ccv      and the part of first order half the difference of v_1 − v_2 between the copies
    loss     **−2 (W_0 − W_b) W_0 = W_b² − W_0² − (W_b − W_0)²**: the mean with the full weight already contains the change of the square of a cubic term;
             the inequality of Jensen loses only the square of its change, and this is what the term u of ym/TwPara gives back
  Reason: the terms of first order in 1/beta alone (quartic term, density of Haar measure, contact term of the ghosts) have second differences which grow
  like the square of the side and do not cancel (numerics in the background Feynman gauge, cert/clay/first_order_l2.py), so the squares of the cubic terms
  are needed.  The bound of the means for the action of the box is a HYPOTHESIS here and OPEN.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwLeft

namespace TwKeep

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)
open TwPara (ParaMean sc cc)
open TwMove (mq Chg)
open TwHops (I2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

include Ea in
theorem fct {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (q0 q1 v : X → R) (T : X → X) (l : X → R) (c : Chg K E I T l) (r : R)
    (h : ∀ x, mq K T l q1 x = K.add r (K.add (q0 x) (v x))) : I (fun x => E (q1 x)) = K.mul (E r) (I (fun x => E (K.add (q0 x) (v x)))) :=
  (c q1).symm.trans ((TwHops.cg K O hI _ _ (fun x => (congrArg E (h x)).trans (Ea _ _))).trans (hI.ml _ _))

include Ea E0 E1 En E2 in
/-- **one step** -/
theorem hop {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (fub : ∀ F : X × X → R, I2 I (fun z => F (z.2, z.1)) = I2 I F) (half : R) (q0 q1 q2 v1 v2 : X → R)
    (T1 T2 : X → X) (l1 l2 : X → R) (c1 : Chg K E I T1 l1) (c2 : Chg K E I T2 l2) (r1 r2 m : R)
    (g1 : ∀ x, mq K T1 l1 q1 x = K.add r1 (K.add (q0 x) (v1 x))) (g2 : ∀ x, mq K T2 l2 q2 x = K.add r2 (K.add (q0 x) (v2 x)))
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
    (h : ParaMean K O E half (fun z : X × X => K.add (q0 z.1) (q0 z.2)) (fun z => K.add (K.add (q0 z.1) (v1 z.1)) (K.add (q0 z.2) (v2 z.2)))
      (fun z => K.add (K.add (q0 z.2) (v1 z.2)) (K.add (q0 z.1) (v2 z.1))) (I2 I) m) :
    O.le (K.mul (K.mul (E (K.add r1 r2)) (E m)) (K.mul (I (fun x => E (q0 x))) (I (fun x => E (q0 x))))) (K.mul (I (fun x => E (q1 x))) (I (fun x => E (q2 x)))) := by
  have a := TwHops.dbl K O E Ea E0 E1 En E2 hI fub half q0 (fun x => K.add (q0 x) (v1 x)) (fun x => K.add (q0 x) (v2 x)) m h1 h0 hh h
  rw [fct K O E Ea hI q0 q1 v1 T1 l1 c1 r1 g1, fct K O E Ea hI q0 q2 v2 T2 l2 c2 r2 g2, Ea r1 r2]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (En r1) (En r2)) (to_sub K O _ _ a)) ?_
  generalize I (fun x => E (K.add (q0 x) (v1 x))) = z1
  generalize I (fun x => E (K.add (q0 x) (v2 x))) = z2
  generalize I (fun x => E (q0 x)) = z
  lib_ring

theorem scv {X : Type} (half : R) (q0 v1 v2 : X → R) (hh : K.mul (tw K) half = K.one) (z : X × X) :
    sc K half (fun z : X × X => K.add (q0 z.1) (q0 z.2)) (fun z => K.add (K.add (q0 z.1) (v1 z.1)) (K.add (q0 z.2) (v2 z.2)))
      (fun z => K.add (K.add (q0 z.2) (v1 z.2)) (K.add (q0 z.1) (v2 z.1))) z = K.mul half (K.add (K.add (v1 z.1) (v2 z.1)) (K.add (v1 z.2) (v2 z.2))) := by
  unfold TwPara.sc
  dsimp only
  generalize q0 z.1 = a
  generalize q0 z.2 = b
  generalize v1 z.1 = x
  generalize v2 z.1 = x'
  generalize v1 z.2 = y
  generalize v2 z.2 = y'
  have e : K.add (K.mul half (K.add (K.add (K.add a x) (K.add b y')) (K.add (K.add b y) (K.add a x')))) (K.neg (K.add a b)) =
      K.add (K.add (K.mul (K.mul (tw K) half) (K.add a b)) (K.neg (K.add a b))) (K.mul half (K.add (K.add x x') (K.add y y'))) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

theorem ccv {X : Type} (half : R) (q0 v1 v2 : X → R) (z : X × X) :
    cc K half (fun z : X × X => K.add (K.add (q0 z.1) (v1 z.1)) (K.add (q0 z.2) (v2 z.2))) (fun z => K.add (K.add (q0 z.2) (v1 z.2)) (K.add (q0 z.1) (v2 z.1))) z =
      K.mul half (K.add (K.add (v1 z.1) (K.neg (v2 z.1))) (K.neg (K.add (v1 z.2) (K.neg (v2 z.2))))) := by
  unfold TwPara.cc
  dsimp only
  lib_ring

/-- **what the inequality of Jensen loses** -/
theorem loss (w0 wb : R) : K.neg (K.mul (tw K) (K.mul (K.add w0 (K.neg wb)) w0)) =
    K.add (K.add (K.mul wb wb) (K.neg (K.mul w0 w0))) (K.neg (K.mul (K.add wb (K.neg w0)) (K.add wb (K.neg w0)))) := by
  unfold tw
  lib_ring

end TwKeep
#print axioms TwKeep.fct
#print axioms TwKeep.hop
#print axioms TwKeep.scv
#print axioms TwKeep.ccv
#print axioms TwKeep.loss
