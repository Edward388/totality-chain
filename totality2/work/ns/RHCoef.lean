/-
  ns/RHCoef.lean — T37 cycle 1848 (goal G858f): the two-parameter comparison mode by mode, uniform in time, over an
  ordered ring. For r ∈ L and the hypotheses of RHUniform.rh_combine:
    rh_coef   ν²·ν·w_r·|u_r − w_r|² ≤ 2X + 2ν²Y
  — each low Fourier coefficient of the restricted fine (l, k) scheme and of the coarse (L, 2k) scheme agree within
  the explicit bound for every time.
  Lean 4 core plus ns/RHUniform, ns/DyadicCoef (term_le).
-/
import ns.RHUniform
import ns.DyadicCoef

namespace RHCoef
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff StepCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem qe_coef (ν k : R) (hν : O.nn ν) (hk : O.nn k) (L : List I) (kz : I → Mode) (u w : I → V3 R) (r : I) (hr : r ∈ L) :
    Le K O.toCone (K.mul ν (K.mul (wt K kz r) (dot3 K (dF K u w r) (dF K u w r)))) (Qe K ν k L kz u w) := by
  have t1 := DyadicCoef.term_le K O (fun p => K.mul (wt K kz p) (dot3 K (dF K u w p) (dF K u w p)))
    (fun p => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) L r hr
  refine le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone ν _ _ hν t1) ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hk (O.nn_sq ν))
    (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L), rfl⟩

theorem rh_coef (ν k X Y : R) (hν : O.nn ν) (hk : O.nn k) (L : List I) (kz : I → Mode) (u v w : I → V3 R)
    (r : I) (hr : r ∈ L)
    (hX : Le K O.toCone (K.mul (K.mul ν ν) (Qe K ν k L kz u v)) X) (hY : Le K O.toCone (Qe K ν k L kz w v) Y) :
    Le K O.toCone (K.mul (K.mul ν ν) (K.mul ν (K.mul (wt K kz r) (dot3 K (dF K u w r) (dF K u w r)))))
      (K.add (K.mul (K.add K.one K.one) X) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) Y))) :=
  le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) (qe_coef K O ν k hν hk L kz u w r hr))
    (RHUniform.rh_combine K O ν k X Y hν hk L kz u v w hX hY)

end Gen
end RHCoef

#print axioms RHCoef.qe_coef
#print axioms RHCoef.rh_coef
