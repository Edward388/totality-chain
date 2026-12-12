/-
  ns/TruncNorms.lean — T37 cycle 1223 (goal G776, piece a): on a fixed truncation |k|_∞ ≤ M + 1 every weighted energy is
  bounded by the plain energy, over an ordered field (c_M = 3(M+1)², w_r ≤ c_M):
    wpow_le   Σ_r w_r^j·|a_r|² ≤ c_M^j·Σ_r |a_r|²   for every j
  So under the CFL energy bound E ≤ E* (CFLGlobal) all the norms Z, A, B, B₄, B₅ entering the step-size Cauchy
  estimate (StepCauchy, LocalDefect, FDk, SmallAlpha) are bounded by c_M^j·E*: for a fixed truncation the implicit
  scheme converges as h → 0 for every initial datum (finite-dimensional global existence).

  Lean 4 core plus ns/CFLStep (wt_le, lsum_le_mem), ns/EnstGronwall (pwr).
-/
import ns.CFLStep
import ns.EnstGronwall

namespace TruncNorms
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstDiff WeightH2 CFLStep EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem pwr_le (x y : R) (hx : O.nn x) (hxy : Le K O.toCone x y) : ∀ j, Le K O.toCone (pwr K x j) (pwr K y j)
  | 0 => le_refl' K O.toCone _
  | j + 1 => by
    have ih := pwr_le x y hx hxy j
    have hpx : O.nn (pwr K x j) := EnstGronwall.pwr_nn K O x hx j
    have hy : O.nn y := TruncRate.nn_of_le K O _ _ hx hxy
    exact TruncRate.mm K O _ _ _ _ hx (TruncRate.nn_of_le K O _ _ hpx ih) hxy ih

theorem wpow_le (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (a : I → V3 R) (j : Nat) :
    Le K O.toCone (lsum K (fun r => K.mul (pwr K (wt K kz r) j) (dot3 K (a r) (a r))) l)
      (K.mul (pwr K (cM K M) j) (lsum K (fun r => dot3 K (a r) (a r)) l)) := by
  rw [← lsum_mul_left]
  apply lsum_le_mem K O
  intro r hr
  have hw : O.nn (wt K kz r) := dot3_nn K O.toCone _
  exact ForceSob.le_mul_right' K O.toCone (pwr_le K O _ _ hw (wt_le K O kz M r (hM r hr)) j) (dot3_nn K O.toCone (a r))

end Gen

end TruncNorms

#print axioms TruncNorms.pwr_le
#print axioms TruncNorms.wpow_le
