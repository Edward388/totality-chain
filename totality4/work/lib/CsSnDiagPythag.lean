/-
  lib/CsSnDiagPythag.lean — T46 shared library: cos² + sin² = 1 for the diagonal cosine and sine of a Cauchy real
  (Archimedean ordered field, 1 ≠ 0; |r_n| ≤ 1; lib/CsDiag, lib/SnDiag, lib/CsSnSqErr).
    diag_pythag     C(r)_(2m+1)² + S(r)_(2m+1)² → 1   (error 36·2⁻ᵐ at index 2m + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnDiag
import lib.CsSnSqErr

namespace LibCsSnDiagPythag
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibSinCosSeries LibCsDiag LibSnDiag LibCsSnSqErr

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **cos² + sin² = 1 along the diagonal.** -/
theorem diag_pythag (arch : ∀ x, ∃ n, le K P x (castN K n)) (r : Nat → R) (hr1 : ∀ n, Close K P K.one (r n) K.zero) :
    Eqv K P (fun m => K.add (K.mul (csD K P F r (2 * m + 1)) (csD K P F r (2 * m + 1)))
      (K.mul (snD K P F r (2 * m + 1)) (snD K P F r (2 * m + 1)))) (constS K.one) := fun e he => by
  have t3 : P.nn (K.add K.one (two K)) := P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)
  have hD : P.nn (K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.add K.one (two K))) :=
    P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)) t3) t3
  obtain ⟨N, hN⟩ := pw_small K P F h10 arch _ hD he
  refine ⟨N, fun m hm => ?_⟩
  have c := cs_sn_sq_err K P F h10 (hr1 (2 * m + 1)) m
  rw [show K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m))
    = K.mul (K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.add K.one (two K))) (LibGeomCauchy.pw K (hv K P F) m)
    by lib_ring] at c
  exact close_mono K P (hN m hm) c

end LibCsSnDiagPythag

#print axioms LibCsSnDiagPythag.diag_pythag
