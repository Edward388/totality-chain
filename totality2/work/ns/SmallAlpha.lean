/-
  ns/SmallAlpha.lean — T37 cycle 1187 (goal G768, piece 1): the Lipschitz rate of StepCauchy under uniform bounds.
  If Z(u_t) ≤ Zb and A(v_t) ≤ Ab for all t, then
    alpha_le   α_t = 2·2ι²C₁·Z(u_t) + 2ι²·135·A(v_t) ≤ 2·2ι²C₁·Zb + 2ι²·135·Ab
  over an ordered field (the hypothesis hαle of StepCauchy.step_cauchy with an explicit α; Zb, Ab from the small-data
  enstrophy and H² bounds EnstGalerkin, EnstH2).

  Lean 4 core plus ns/StepCauchy (alpha).
-/
import ns.StepCauchy

namespace SmallAlpha
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz StepCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem alpha_le (ι Zb Ab : R) (Rc : Nat) (l : List I) (kz : I → Mode) (u v : Nat → I → V3 R) (t : Nat)
    (hZ : Le K O.toCone (Zs K l kz u t) Zb) (hA : Le K O.toCone (As K l kz v t) Ab) :
    Le K O.toCone (alpha K inv ι Rc l kz u v t)
      (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) Zb)))
        (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))) := by
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (iv_nn K O inv mul_inv h10 Rc))
  exact le_add' K O.toCone _ _ _ _
    (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (le_mul_nn K O.toCone _ _ _ nC1 hZ)))
    (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone 135) hA)))

end Gen

end SmallAlpha

#print axioms SmallAlpha.alpha_le
