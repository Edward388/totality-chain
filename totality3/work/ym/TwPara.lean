/-
  ym/TwPara — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 77): a shift of the background, bounded below through
  means in the measure which is not shifted; no Gaussian integral is needed.
  x stands for all variables which are integrated, the fast part of the constant mode and the modes together.  q_0, q_1, q_2 are the exponents for the
  backgrounds 0, b and −b, and a symmetry τ of the integral changes the sign of b: q_0(τx) = q_0(x), q_1(τx) = q_2(x), q_2(τx) = q_1(x).
    s = (q_1 + q_2)/2 − q_0     the second difference of the exponent itself (it lowers the integral)
    c = (q_1 − q_2)/2           the part of first order, u = c²/2 (it raises the integral)
    lg       u ≥ 0 gives E(u − u²) ≤ 1 + u
    pt       2 E(q_0) E(s + u − u²) ≤ E(q_1) + E(q_2)
    ParaMean the statement: the mean of s + u − u² with the weight E(q_0) is at least m
    para     **ParaMean gives I(E(q_1)) ≥ E(m) I(E(q_0))**
    two      the bounds of the means of s, of u and of u² may be proved one by one
  Everything is a mean of a polynomial in one measure, that of the background 0; the quadratic form of the modes may fail to be positive.
  The rule 2 + a² ≤ E(a) + E(−a) of the exponential function is used as a rule for E.  ParaMean for the action of the box is a HYPOTHESIS here and OPEN.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwKnot

namespace TwPara

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)
open TwAvgd (hz)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

/-- u − u² -/
def lw (u : R) : R := K.add u (K.neg (K.mul u u))

include Ea E0 E1 En in
/-- **a lower bound of the logarithm of 1 + u** -/
theorem lg (u : R) (u0 : O.le K.zero u) (h1 : O.le K.zero K.one) : O.le (E (lw K u)) (K.add K.one u) := by
  have z : K.mul (E (lw K u)) (E (K.neg (lw K u))) = K.one := by
    rw [← Ea, ← E0]
    exact congrArg E (by lib_ring)
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ h1 u0) (En (lw K u))) (to_sub K O _ _ (E1 (K.neg (lw K u))))
  have b := O.mul_nonneg _ _ (En (lw K u)) (O.mul_nonneg _ _ u0 (O.mul_nonneg _ _ u0 u0))
  refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
  revert z
  generalize E (K.neg (lw K u)) = y
  unfold lw
  generalize E (K.add u (K.neg (K.mul u u))) = x
  intro z
  have e : K.add (K.mul (K.mul (K.add K.one u) x) (K.add y (K.neg (K.add K.one (K.neg (K.add u (K.neg (K.mul u u)))))))) (K.mul x (K.mul u (K.mul u u))) =
      K.add (K.mul (K.add K.one u) (K.mul x y)) (K.neg x) := by lib_ring
  rw [e, z]
  lib_ring

section
variable {X : Type} (half : R) (q0 q1 q2 : X → R)

/-- the second difference -/
def sc (x : X) : R := K.add (K.mul half (K.add (q1 x) (q2 x))) (K.neg (q0 x))
/-- the first order -/
def cc (x : X) : R := K.mul half (K.add (q1 x) (K.neg (q2 x)))
/-- half its square -/
def uu (x : X) : R := K.mul half (K.mul (cc K half q1 q2 x) (cc K half q1 q2 x))

/-- **the mean in the measure which is not shifted** -/
def ParaMean (I : (X → R) → R) (m : R) : Prop :=
  O.le (K.mul m (I (fun x => E (q0 x)))) (I (fun x => K.mul (E (q0 x)) (K.add (sc K half q0 q1 q2 x) (lw K (uu K half q1 q2 x)))))

include Ea E0 E1 En E2 in
theorem pt (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (x : X) :
    O.le (K.mul (tw K) (K.mul (E (q0 x)) (E (K.add (sc K half q0 q1 q2 x) (lw K (uu K half q1 q2 x)))))) (K.add (E (q1 x)) (E (q2 x))) := by
  have r1 : q1 x = K.add (K.add (q0 x) (sc K half q0 q1 q2 x)) (cc K half q1 q2 x) := by
    refine (hz K half (q1 x) hh).symm.trans ?_
    unfold sc cc tw
    lib_ring
  have r2 : q2 x = K.add (K.add (q0 x) (sc K half q0 q1 q2 x)) (K.neg (cc K half q1 q2 x)) := by
    refine (hz K half (q2 x) hh).symm.trans ?_
    unfold sc cc tw
    lib_ring
  have g1 := (congrArg E r1).trans ((Ea _ _).trans (congrArg (fun z => K.mul z (E (cc K half q1 q2 x))) (Ea _ _)))
  have g2 := (congrArg E r2).trans ((Ea _ _).trans (congrArg (fun z => K.mul z (E (K.neg (cc K half q1 q2 x)))) (Ea _ _)))
  have u0 : O.le K.zero (uu K half q1 q2 x) := O.mul_nonneg _ _ h0 (TwistGap.sq0 K O _)
  have a := lg K O E Ea E0 E1 En (uu K half q1 q2 x) u0 h1
  have b := E2 (cc K half q1 q2 x)
  have d : K.mul (tw K) (uu K half q1 q2 x) = K.mul (cc K half q1 q2 x) (cc K half q1 q2 x) := by
    unfold uu
    have e : K.mul (tw K) (K.mul half (K.mul (cc K half q1 q2 x) (cc K half q1 q2 x))) = K.mul (K.mul (tw K) half) (K.mul (cc K half q1 q2 x) (cc K half q1 q2 x)) := by
      generalize tw K = t
      lib_ring
    rw [e, hh]
    exact K.one_mul _
  rw [← d] at b
  have w0 := O.mul_nonneg _ _ (En (q0 x)) (En (sc K half q0 q1 q2 x))
  have t2 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  rw [g1, g2, Ea]
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ w0 (to_sub K O _ _ b)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 t2) (to_sub K O _ _ a))) ?_
  generalize E (lw K (uu K half q1 q2 x)) = z
  generalize E (cc K half q1 q2 x) = z1
  generalize E (K.neg (cc K half q1 q2 x)) = z2
  generalize uu K half q1 q2 x = u
  generalize E (q0 x) = v
  generalize E (sc K half q0 q1 q2 x) = w
  generalize tw K = t
  lib_ring

include Ea E0 E1 En E2 in
/-- **the shifted integral through means in the measure which is not shifted** -/
theorem para {I : (X → R) → R} (hI : Itg K O X I) (τ : X → X) (inv : ∀ f : X → R, I (fun x => f (τ x)) = I f) (hq : ∀ x, q1 (τ x) = q2 x) (m : R)
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (h : ParaMean K O E half q0 q1 q2 I m) :
    O.le (K.mul (E m) (I (fun x => E (q0 x)))) (I (fun x => E (q1 x))) := by
  refine O.le_trans _ _ _ (TwEven.jen K O E Ea E1 En hI (fun x => E (q0 x)) _ (fun x => En _) m h) ?_
  have a := hI.mo _ _ (pt K O E Ea E0 E1 En E2 half q0 q1 q2 h1 h0 hh)
  have s : I (fun x => E (q2 x)) = I (fun x => E (q1 x)) := by
    have t := inv (fun x => E (q1 x))
    have e : (fun x => E (q1 (τ x))) = (fun x => E (q1 (τ x))) := rfl
    refine O.le_antisymm _ _ ?_ ?_
    · exact O.le_trans _ _ _ (hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (congrArg E (hq x)).symm)) (R2aAbs.leq K O _ _ t)
    · exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ t.symm) (hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (congrArg E (hq x))))
  rw [hI.ml, hI.ad, s] at a
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ a)) ?_
  generalize I (fun x => E (q1 x)) = u
  generalize I (fun x => K.mul (E (q0 x)) (E (K.add (sc K half q0 q1 q2 x) (lw K (uu K half q1 q2 x))))) = v
  have e : K.mul half (K.add (K.add u u) (K.neg (K.mul (tw K) v))) = K.mul (K.mul (tw K) half) (K.add u (K.neg v)) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

/-- **three means** -/
theorem two {I : (X → R) → R} (hI : Itg K O X I) (a b d : R)
    (ha : O.le (K.neg (K.mul a (I (fun x => E (q0 x))))) (I (fun x => K.mul (E (q0 x)) (sc K half q0 q1 q2 x))))
    (hb : O.le (K.mul b (I (fun x => E (q0 x)))) (I (fun x => K.mul (E (q0 x)) (uu K half q1 q2 x))))
    (hd : O.le (I (fun x => K.mul (E (q0 x)) (K.mul (uu K half q1 q2 x) (uu K half q1 q2 x)))) (K.mul d (I (fun x => E (q0 x))))) :
    ParaMean K O E half q0 q1 q2 I (K.add b (K.neg (K.add a d))) := by
  have s : O.le (I (fun x => K.add (K.mul (E (q0 x)) (sc K half q0 q1 q2 x)) (K.add (K.mul (E (q0 x)) (uu K half q1 q2 x)) (K.mul (K.neg K.one) (K.mul (E (q0 x)) (K.mul (uu K half q1 q2 x) (uu K half q1 q2 x)))))))
      (I (fun x => K.mul (E (q0 x)) (K.add (sc K half q0 q1 q2 x) (lw K (uu K half q1 q2 x))))) := hI.mo _ _ (fun x => R2aAbs.leq K O _ _ (by
    unfold lw
    generalize E (q0 x) = p
    generalize sc K half q0 q1 q2 x = y
    generalize uu K half q1 q2 x = z
    lib_ring))
  rw [hI.ad, hI.ad, hI.ml] at s
  unfold ParaMean
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ ha) (to_sub K O _ _ hb)) (to_sub K O _ _ hd)) ?_) s
  generalize I (fun x => E (q0 x)) = z
  generalize I (fun x => K.mul (E (q0 x)) (sc K half q0 q1 q2 x)) = z1
  generalize I (fun x => K.mul (E (q0 x)) (uu K half q1 q2 x)) = z2
  generalize I (fun x => K.mul (E (q0 x)) (K.mul (uu K half q1 q2 x) (uu K half q1 q2 x))) = z3
  lib_ring
end

end TwPara
#print axioms TwPara.lg
#print axioms TwPara.pt
#print axioms TwPara.para
#print axioms TwPara.two
