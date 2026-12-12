/-
  lib/SnTwoPos.lean — T46 shared library: sin 2 > 0, i.e. the sine limit at 2 is at least 2 m n − e for e ≤ 1,
  where m = 1 − h² (sin 1 ≥ m) and n = 5 h⁴ (cos 1 ≥ n); 2 m n = 15/32 (Archimedean ordered field, 1 ≠ 0).
    m_nn                    m ≥ 0
    sn_two_pos              sn (2·1) n → S2, 0 < e ≤ 1 ⇒ 2 m n − e ≤ S2
  Proof: S2 ≈ 2 S C, and S C ≥ m n − 2d − 3d² from (S − m + d)(C − n + d) ≥ 0 with S, C ≤ 1 + d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsTwoNeg
import lib.CsNearFourth

namespace LibSnTwoPos
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsAlt2
  LibCsSnDouble LibCsSnCauchy LibCsTwoNeg LibCsNearFourth LibSnCsAlt

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem m_nn : P.nn (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) := by
  have E := hv_two K P F h10
  rw [show K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))) = K.add (hv K P F) (K.mul (hv K P F) (hv K P F)) by
    unfold two at E; unfold sub; lib_lc K [E] [K.neg (K.add (hv K P F) K.one)]]
  exact P.nn_add _ _ (hv_nn K P F h10) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10))

include h10 in
/-- **sin 2 ≥ 15/32** (up to e ≤ 1). -/
theorem sn_two_pos (arch : ∀ x, ∃ n, le K P x (castN K n)) {C S S2 e : R}
    (hC : SConv K P (kSp K P) (cs K P F K.one) C) (hS : SConv K P (kSp K P) (sn K P F K.one) S)
    (hS2 : SConv K P (kSp K P) (sn K P F (K.mul (two K) K.one)) S2) (he : PosE K P e) (he1 : le K P e K.one) :
    le K P (sub K (K.mul (two K) (K.mul (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))))
      (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))))) e) S2 := by
  have h1 := half_pos K P F he
  have h2 := half_pos K P F h1
  have h3 := half_pos K P F h2
  have h4 := half_pos K P F h3
  have H1 := half_add K P F he
  have H2 := half_add K P F h1
  have H3 := half_add K P F h2
  have H4 := half_add K P F h3
  have hv0 := hv_nn K P F h10
  have hn : P.nn (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) :=
    P.nn_mul _ _ (P.nn_add _ _ (LibOF.nn_one K P) (P.nn_add _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)))
      (P.nn_mul _ _ (P.nn_mul _ _ hv0 hv0) (P.nn_mul _ _ hv0 hv0))
  have hm := m_nn K P F h10
  have b1 := (sn_double K P F h10 arch (one_close K P) hC hS hS2 _ h2).2
  have b5 := sn_lim_lin K P F h10 (LibOF.nn_one K P) (one_le_one K P) hS _ h4
  have b6 := cs_one_pos K P F h10 (one_close K P) hC _ h4
  have b3 := sn_lim_upper K P F h10 (LibOF.nn_one K P) (one_le_one K P) hS _ h4
  have b4 := cs_lim_upper K P F h10 (LibOF.nn_one K P) (one_le_one K P) hC _ h4
  have d0 := h4.1
  have tt : P.nn (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (sub K (half K P F (half K P F e)) (sub K (K.mul (two K) (K.mul S C)) S2)) (K.mul (two K) (K.mul (sub K S (sub K (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e)))))) (sub K C (sub K (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e))))))))) (K.mul (two K) (K.mul (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (sub K S (sub K (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e))))))))) (K.mul (two K) (K.mul (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (sub K C (sub K (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e))))))))) (K.mul (two K) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (sub K (K.add K.one (half K P F (half K P F (half K P F (half K P F e))))) S)))) (K.mul (two K) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (sub K (K.add K.one (half K P F (half K P F (half K P F (half K P F e))))) C)))) (K.mul (two K) (half K P F (half K P F (half K P F (half K P F e)))))) (K.mul (K.mul (two K) (K.add K.one (two K))) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (sub K K.one e)))) (K.mul (K.mul (K.mul (two K) (K.add K.one (K.mul (two K) (two K)))) (K.mul (K.add K.one (two K)) (K.add K.one (two K)))) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (half K P F (half K P F (half K P F (half K P F e))))))) :=
    P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _
    b1 (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ b5 b6)))
    (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ hn b5)))
    (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ hm b6)))
    (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ d0 b3)))
    (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ d0 b4)))
    (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) d0))
    (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)))
      (P.nn_mul _ _ d0 he1)))
    (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_add _ _ (LibOF.nn_one K P)
      (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))))
      (P.nn_mul _ _ (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)) (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P))))
      (P.nn_sq _))
  show P.nn (sub K S2 (sub K (K.mul (two K) (K.mul (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))))) e))
  rw [show K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (sub K (half K P F (half K P F e)) (sub K (K.mul (two K) (K.mul S C)) S2)) (K.mul (two K) (K.mul (sub K S (sub K (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e)))))) (sub K C (sub K (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e))))))))) (K.mul (two K) (K.mul (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (sub K S (sub K (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e))))))))) (K.mul (two K) (K.mul (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (sub K C (sub K (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (half K P F (half K P F (half K P F (half K P F e))))))))) (K.mul (two K) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (sub K (K.add K.one (half K P F (half K P F (half K P F (half K P F e))))) S)))) (K.mul (two K) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (sub K (K.add K.one (half K P F (half K P F (half K P F (half K P F e))))) C)))) (K.mul (two K) (half K P F (half K P F (half K P F (half K P F e)))))) (K.mul (K.mul (two K) (K.add K.one (two K))) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (sub K K.one e)))) (K.mul (K.mul (K.mul (two K) (K.add K.one (K.mul (two K) (two K)))) (K.mul (K.add K.one (two K)) (K.add K.one (two K)))) (K.mul (half K P F (half K P F (half K P F (half K P F e)))) (half K P F (half K P F (half K P F (half K P F e)))))) = sub K S2 (sub K (K.mul (two K) (K.mul (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))))) e) by
    unfold two; unfold sub
    lib_lc K [H1, H2, H3, H4] [(K.add K.one (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.add K.one K.one))) (half K P F (half K P F (half K P F (half K P F e)))))), K.mul (K.add K.one K.one) (K.add K.one (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.add K.one K.one))) (half K P F (half K P F (half K P F (half K P F e)))))),
      K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.add K.one K.one))) (half K P F (half K P F (half K P F (half K P F e))))))) (K.neg K.one),
      K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) (K.add K.one (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.add K.one K.one))) (half K P F (half K P F (half K P F (half K P F e)))))))
        (K.neg (K.add K.one K.one))]] at tt
  exact tt

end LibSnTwoPos

#print axioms LibSnTwoPos.m_nn
#print axioms LibSnTwoPos.sn_two_pos
