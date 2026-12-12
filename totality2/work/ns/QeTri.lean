/-
  ns/QeTri.lean — T37 cycle 1135 (goal G740): one norm for the truncation and step-size comparisons.
  Over any commutative ring with a nonnegative cone:
    qe_tri     Qe(u, w) ≤ 2·Qe(u, v) + 2·Qe(v, w)        (|x + y|² ≤ 2|x|² + 2|y|² per mode)
    q_eq_qe    the quantity Q(νZl, hν²Al) of TruncRate/TruncCauchy at time T is Qe(restr A_T, B_T) on the low modes
  so a solution (truncation N, step k) and the refined one (truncation N', step k/2ʲ) are compared by splitting at the
  intermediate solution (truncation N', step k): truncation part from TruncRate, step part from StepCauchy/Dyadic.

  Lean 4 core plus ns/StepCauchy (Qe, dF_split), ns/TruncCauchy (Zl, Al), ns/ForceTwoScale (sq2).
-/
import ns.StepCauchy
import ns.TruncCauchy

namespace QeTri
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff StepCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem qe_tri (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v w : I → V3 R) :
    Le K O.toCone (Qe K ν k l kz u w)
      (K.add (K.mul (K.add K.one K.one) (Qe K ν k l kz u v)) (K.mul (K.add K.one K.one) (Qe K ν k l kz v w))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have pt : ∀ (μ : I → R), (∀ r, O.nn (μ r)) →
      Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K u w r) (dF K u w r))) l)
        (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (μ r) (dot3 K (dF K u v r) (dF K u v r))) l))
          (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (μ r) (dot3 K (dF K v w r) (dF K v w r))) l))) := by
    intro μ hμ
    have t := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (μ r) _ _ (hμ r) (sq2 K O (dF K v w r) (dF K u v r))) l
    have e : lsum K (fun r => K.mul (μ r) (dot3 K (dF K u w r) (dF K u w r))) l
        = lsum K (fun r => K.mul (μ r) (dot3 K (add3 K (dF K v w r) (dF K u v r)) (add3 K (dF K v w r) (dF K u v r)))) l :=
      lsum_ext K _ _ (fun r => by rw [dF_split K u v w r]) l
    rw [e]
    refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
    rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    exact lsum_ext K _ _ (fun r => by lib_ring) l
  have a := pt (wt K kz) hw
  have b := pt (fun r => K.mul (wt K kz r) (wt K kz r)) (fun r => O.nn_sq _)
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone ν _ _ hν a)
    (le_mul_nn K O.toCone (K.mul k (K.mul ν ν)) _ _ (O.nn_mul _ _ hk (O.nn_sq ν)) b)
  unfold Qe
  refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
  generalize lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K u v r) (dF K u v r))) l = Z1
  generalize lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K v w r) (dF K v w r))) l = Z2
  generalize lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K u v r) (dF K u v r))) l = A1
  generalize lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K v w r) (dF K v w r))) l = A2
  lib_ring

theorem q_eq_qe (ν h : R) (L : List I) (kz : I → Mode) (A B : Nat → I → V3 R) (T : Nat) :
    Q K ν h (fun t => TruncCauchy.Zl K kz L (dF K (A t) (B t))) (fun t => TruncCauchy.Al K kz L (dF K (A t) (B t))) T
      = Qe K ν h L kz (A T) (B T) := rfl

end Gen

end QeTri

#print axioms QeTri.qe_tri
#print axioms QeTri.q_eq_qe
