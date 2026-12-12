/-
  lib/CsTwoNeg.lean — T46 shared library: cos 2 < 0, i.e. the cosine limit at 2 is at most −1/8 + e
  (Archimedean ordered field, 1 ≠ 0; h = 1/2).
    one_close               |1| ≤ 1
    cs_two_neg              cs (2·1) n → C2 ⇒ C2 ≤ e − h³
  Proof: C2 ≈ C² − S² (double angle), C² ≈ 1 − S² (Pythagoras), S ≥ 3/4 − e (CsAlt2) and
  S² ≥ (3/2) S − 9/16, so C2 ≲ 1 − 2 S² ≤ 17/8 − 3 S ≤ −1/8.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAlt2
import lib.CsSnDouble
import lib.CsSnPythag

namespace LibCsTwoNeg
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsAlt2
  LibCsSnDouble LibCsSnPythag LibCsSnCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem one_le_one : le K P K.one K.one := by
  show P.nn (sub K K.one K.one); rw [show sub K K.one K.one = K.zero by unfold sub; lib_ring]; exact P.nn_zero

theorem one_close : Close K P K.one K.one K.zero :=
  nn_close K P (LibOF.nn_one K P) (one_le_one K P)

include h10 in
/-- **cos 2 ≤ −1/8** (up to e). -/
theorem cs_two_neg (arch : ∀ x, ∃ n, le K P x (castN K n)) {C S C2 : R}
    (hC : SConv K P (kSp K P) (cs K P F K.one) C) (hS : SConv K P (kSp K P) (sn K P F K.one) S)
    (hC2 : SConv K P (kSp K P) (cs K P F (K.mul (two K) K.one)) C2) :
    ∀ e, PosE K P e → le K P C2 (sub K e (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) := by
  intro e he
  have he2 := half_pos K P F he
  have hq := half_pos K P F he2
  have hr := half_pos K P F hq
  have H1 := half_add K P F he
  have H2 := half_add K P F he2
  have H3 := half_add K P F hq
  have E := hv_two K P F h10
  have a1 := (cs_double K P F h10 arch (one_close K P) hC hS hC2 _ hq).1
  have a2 := (cs_sn_pythag K P F h10 arch (one_close K P) hC hS _ hq).1
  have a4 := sn_lim_lin K P F h10 (LibOF.nn_one K P) (one_le_one K P) hS _ hr
  have a3 := P.nn_sq (sub K S (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))))
  have hm : P.nn (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))))) := by
    rw [show K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))))
      = K.add K.one (two K) by
        have E' := E; unfold two at E' ⊢; unfold sub
        lib_lc K [E'] [K.neg (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one)]]
    exact P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)
  have t := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ a1 a2) (P.nn_add _ _ a3 a3)) (P.nn_mul _ _ hm a4)) hr.1
  unfold two at E
  rw [show K.add (K.add (K.add (K.add
        (sub K (half K P F (half K P F e)) (sub K C2 (K.add (K.mul C C) (K.neg (K.mul S S)))))
        (sub K (half K P F (half K P F e)) (sub K (K.add (K.mul C C) (K.mul S S)) K.one)))
        (K.add (K.mul (sub K S (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))))
          (sub K S (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))))))
          (K.mul (sub K S (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))))
          (sub K S (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))))))))
        (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))))
          (sub K S (sub K (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (half K P F (half K P F (half K P F e)))))))
        (half K P F (half K P F (half K P F e)))
    = sub K (sub K e (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) C2 by
    unfold sub
    lib_lc K [H1, H2, H3, E] [K.one, K.add K.one K.one, K.add K.one K.one,
      K.neg (K.add (K.add (K.mul (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one) (half K P F (half K P F (half K P F e))))
        (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) (K.neg (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one)))]] at t
  exact t

end LibCsTwoNeg

#print axioms LibCsTwoNeg.one_le_one
#print axioms LibCsTwoNeg.one_close
#print axioms LibCsTwoNeg.cs_two_neg
