/-
  lib/CsSnPythag.lean — T46 shared library: cos² + sin² = 1 for the cosine and sine limits on |x| ≤ 1,
  up to any e > 0 (Archimedean ordered field, 1 ≠ 0).
    cs_sn_pythag            cs x n → C, sn x n → S ⇒ |C² + S² − 1| ≤ e for every e > 0
  (CsSnSqErr.cs_sn_sq_err along n = 2m + 1 and the limits of products and sums.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnSqErr
import lib.SConvField

namespace LibCsSnPythag
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsSnSqErr

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **cos² + sin² = 1** for the limits (approximate form). -/
theorem cs_sn_pythag (arch : ∀ x, ∃ n, le K P x (castN K n)) {x C S : R} (hx : Close K P K.one x K.zero)
    (hC : SConv K P (kSp K P) (cs K P F x) C) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → Close K P e (K.add (K.mul C C) (K.mul S S)) K.one := fun e he => by
  have hh := half_pos K P F he
  have ha := LibSConvField.sconv_add K P F (LibSConvField.sconv_mul K P F h10 hC hC) (LibSConvField.sconv_mul K P F h10 hS hS)
  obtain ⟨N1, h1⟩ := ha _ hh
  have hD : P.nn (K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.add K.one (two K))) :=
    P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))
      (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P))) (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P))
  obtain ⟨N2, h2⟩ := pw_small K P F h10 arch _ hD hh
  have hm : N1 ≤ 2 * (N1 + N2) + 1 :=
    Nat.le_trans (Nat.le_add_right N1 N2) (Nat.le_trans (by show N1 + N2 ≤ 2 * (N1 + N2); lib_nat_le) (Nat.le_succ _))
  have c1 : Close K P (half K P F e)
      (K.add (K.mul (cs K P F x (2 * (N1 + N2) + 1)) (cs K P F x (2 * (N1 + N2) + 1)))
        (K.mul (sn K P F x (2 * (N1 + N2) + 1)) (sn K P F x (2 * (N1 + N2) + 1))))
      (K.add (K.mul C C) (K.mul S S)) := h1 _ hm
  have b := h2 (N1 + N2) (Nat.le_add_left N2 N1)
  have c2 := close_mono K P (by
      rw [show K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K)))
          (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) (N1 + N2)))
        = K.mul (K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.add K.one (two K)))
          (LibGeomCauchy.pw K (hv K P F) (N1 + N2)) by lib_ring]
      exact b) (cs_sn_sq_err K P F h10 hx (N1 + N2))
  have c := close_tri K P (close_symm K P c1) c2
  rw [half_add K P F he] at c
  exact c

end LibCsSnPythag

#print axioms LibCsSnPythag.cs_sn_pythag
