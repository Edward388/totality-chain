/-
  lib/CsDecr12.lean — T46 shared library: the cosine limit decreases at a definite rate on [1, 2]
  (Archimedean ordered field, 1 ≠ 0; q3 = 1 − 1/4 = 3/4).
    nn_of_le                a ≤ b, 0 ≤ a ⇒ 0 ≤ b
    q3_nn                   q3 ≥ 0
    cs_decr12               0 ≤ d ≤ m, m + d ≤ 1, e ≤ 1 ⇒ cos(1 + m − d) − cos(1 + m + d) ≥ (1/4)(3/4) d − 16 e
  Proof: cos(1 + a) = cos 1 cos a − sin 1 sin a (CsAddLim), cos a ≥ cos b on [0,1] (CsMono),
  sin b − sin a = 2 cos m sin d (CsDiffSmall), sin 1 ≥ 1/2, cos m ≥ 1/4, sin d ≥ 3d/4 − e.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsDiffSmall
import lib.CsMono
import lib.CsAlt2
import lib.CsTwoNeg
import lib.EtBound2
import lib.ExpLimNeZero
import lib.SConvRecip

namespace LibCsDecr12
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsAddLim LibCsSnLimSub
  LibCsDiffSmall LibEtBound2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- 3/4 = 1 − (1/2)². -/
def q3 : R := sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F))

theorem nn_of_le {a b : R} (h : le K P a b) (ha : P.nn a) : P.nn b := by
  have t := P.nn_add _ _ h ha
  rw [show K.add (sub K b a) a = b by unfold sub; lib_ring] at t
  exact t

include h10 in
theorem q3_nn : P.nn (q3 K P F) := by
  have E := hv_two K P F h10
  have t := P.nn_add _ _ (hv_nn K P F h10) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10))
  rw [show K.add (hv K P F) (K.mul (hv K P F) (hv K P F)) = q3 K P F by
    unfold q3; unfold two at E; unfold sub; lib_lc K [E] [K.add (hv K P F) K.one]] at t
  exact t

include h10 in
/-- **The cosine limit decreases at rate ≥ 3/32 on [1, 2].** -/
theorem cs_decr12 (arch : ∀ x, ∃ n, le K P x (castN K n)) {m d C1 S1 Ca Sa Cb Sb Cm Sm Cd Sd Cx Cy : R}
    (hd0 : P.nn d) (hdm : le K P d m) (hb1 : le K P (K.add m d) K.one)
    (hC1 : SConv K P (kSp K P) (cs K P F K.one) C1) (hS1 : SConv K P (kSp K P) (sn K P F K.one) S1)
    (hCa : SConv K P (kSp K P) (cs K P F (K.add m (K.neg d))) Ca) (hSa : SConv K P (kSp K P) (sn K P F (K.add m (K.neg d))) Sa)
    (hCb : SConv K P (kSp K P) (cs K P F (K.add m d)) Cb) (hSb : SConv K P (kSp K P) (sn K P F (K.add m d)) Sb)
    (hCm : SConv K P (kSp K P) (cs K P F m) Cm) (hSm : SConv K P (kSp K P) (sn K P F m) Sm)
    (hCd : SConv K P (kSp K P) (cs K P F d) Cd) (hSd : SConv K P (kSp K P) (sn K P F d) Sd)
    (hCx : SConv K P (kSp K P) (cs K P F (K.add K.one (K.add m (K.neg d)))) Cx)
    (hCy : SConv K P (kSp K P) (cs K P F (K.add K.one (K.add m d))) Cy) :
    ∀ e, PosE K P e → le K P e K.one →
      le K P (sub K (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul d (q3 K P F))) (K.mul (S16 K) e)) (sub K Cx Cy) := by
  intro e he he1
  have E := hv_two K P F h10
  have hv0 := hv_nn K P F h10
  have hm0 : P.nn m := nn_of_le K P hdm hd0
  have hm1 : le K P m K.one := le_trans K P (by
    show P.nn (sub K (K.add m d) m); rw [show sub K (K.add m d) m = d by unfold sub; lib_ring]; exact hd0) hb1
  have hd1 : le K P d K.one := le_trans K P hdm hm1
  have ha0 : P.nn (K.add m (K.neg d)) := hdm
  have hab : le K P (K.add m (K.neg d)) (K.add m d) := by
    show P.nn (sub K (K.add m d) (K.add m (K.neg d)))
    rw [show sub K (K.add m d) (K.add m (K.neg d)) = K.add d d by unfold sub; lib_ring]; exact P.nn_add _ _ hd0 hd0
  have ha1 : le K P (K.add m (K.neg d)) K.one := le_trans K P hab hb1
  have cl1 := LibCsTwoNeg.one_close K P
  have cla := LibCsSnCauchy.nn_close K P ha0 ha1
  have clm := LibCsSnCauchy.nn_close K P hm0 hm1
  have cld := LibCsSnCauchy.nn_close K P hd0 hd1
  have h4 : PosE K P (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) :=
    LibSConvRecip.posE_mul K P F (LibSConvRecip.posE_mul K P F (LibExpLimNeZero.hv_pos K P F h10) (LibExpLimNeZero.hv_pos K P F h10))
      (LibSConvRecip.posE_mul K P F (LibExpLimNeZero.hv_pos K P F h10) (LibExpLimNeZero.hv_pos K P F h10))
  have h2 : PosE K P (K.mul (hv K P F) (hv K P F)) := LibSConvRecip.posE_mul K P F (LibExpLimNeZero.hv_pos K P F h10) (LibExpLimNeZero.hv_pos K P F h10)
  -- lower bounds without e
  have c1lo := LibCsNearFourth.cs_one_pos K P F h10 cl1 hC1 _ h4
  have C1nn : P.nn C1 := nn_of_le K P c1lo (by
    rw [show sub K (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))
      = K.mul (K.add (two K) (two K)) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) by unfold sub; lib_ring]
    exact P.nn_mul _ _ (P.nn_add _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)) h4.1)
  have s1lo' := LibCsAlt2.sn_lim_lin K P F h10 (LibOF.nn_one K P) (LibCsTwoNeg.one_le_one K P) hS1 _ h2
  have s1lo : le K P (hv K P F) S1 := by
    rw [show sub K (K.mul K.one (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) (K.mul (hv K P F) (hv K P F)) = (hv K P F) by
      unfold two at E; unfold sub; lib_lc K [E] [K.neg (K.add (hv K P F) K.one)]] at s1lo'
    exact s1lo'
  have S1nn : P.nn S1 := nn_of_le K P s1lo hv0
  have cmlo' := LibCsNearFourth.cs_one_pos K P F h10 clm hCm _ h4
  have cmlo : le K P (K.mul (hv K P F) (hv K P F)) Cm := by
    rw [show sub K (K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))
      = K.mul (hv K P F) (hv K P F) by unfold two at E ⊢; unfold sub; lib_lc K [E] [K.mul (K.mul (hv K P F) (hv K P F)) (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one)]] at cmlo'
    exact cmlo'
  have Cmnn : P.nn Cm := nn_of_le K P cmlo (P.nn_mul _ _ hv0 hv0)
  -- upper bounds
  have c1hi := LibSnCsAlt.cs_lim_upper K P F h10 (LibOF.nn_one K P) (LibCsTwoNeg.one_le_one K P) hC1 e he
  have s1hi := LibSnCsAlt.sn_lim_upper K P F h10 (LibOF.nn_one K P) (LibCsTwoNeg.one_le_one K P) hS1 e he
  have cmhi := LibSnCsAlt.cs_lim_upper K P F h10 hm0 hm1 hCm e he
  -- approximations
  have A := cs_add_lim K P F h10 arch cl1 cla hC1 hCa hS1 hSa hCx e he
  have B := cs_add_lim K P F h10 arch cl1 (LibCsSnCauchy.nn_close K P (P.nn_add _ _ hm0 hd0) hb1) hC1 hCb hS1 hSb hCy e he
  have D := sn_diff_prod K P F h10 arch clm cld hCm hCd hSm hSd hSa hSb e he
  have M := LibCsMono.cs_lim_mono K P F h10 ha0 hab hb1 hCb hCa e he
  have sdlo : le K P (sub K (K.mul d (q3 K P F)) e) Sd := LibCsAlt2.sn_lim_lin K P F h10 hd0 hd1 hSd e he
  have hq := q3_nn K P F h10
  have dq : P.nn (K.mul d (q3 K P F)) := P.nn_mul _ _ hd0 hq
  have pr := LibExpBound.le_mul2 K P S1nn Cmnn s1hi cmhi
  have p1 : P.nn (sub K e (sub K (K.add (K.mul C1 Ca) (K.neg (K.mul S1 Sa))) Cx)) := A.2
  have p2 : P.nn (sub K e (sub K Cy (K.add (K.mul C1 Cb) (K.neg (K.mul S1 Sb))))) := B.1
  have p3 : P.nn (K.mul C1 (sub K (K.add Ca e) Cb)) := P.nn_mul _ _ C1nn M
  have p4 : P.nn (K.mul e (sub K (K.add K.one e) C1)) := P.nn_mul _ _ he.1 c1hi
  have p5 : P.nn (K.mul e (sub K K.one e)) := P.nn_mul _ _ he.1 he1
  have p6 : P.nn (K.mul S1 (sub K e (sub K (K.mul (two K) (K.mul Cm Sd)) (sub K Sb Sa)))) := P.nn_mul _ _ S1nn D.2
  have p7 : P.nn (K.mul e (sub K (K.add K.one e) S1)) := P.nn_mul _ _ he.1 s1hi
  have p8 : P.nn (K.mul (two K) (K.mul (K.mul S1 Cm) (sub K Sd (sub K (K.mul d (q3 K P F)) e)))) := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ (P.nn_mul _ _ S1nn Cmnn) sdlo)
  have p9a : P.nn (K.mul (two K) (K.mul (K.mul (sub K S1 (hv K P F)) Cm) (K.mul d (q3 K P F)))) := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ (P.nn_mul _ _ s1lo Cmnn) dq)
  have p9b : P.nn (K.mul (two K) (K.mul (K.mul (hv K P F) (sub K Cm (K.mul (hv K P F) (hv K P F)))) (K.mul d (q3 K P F)))) := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ (P.nn_mul _ _ hv0 cmlo) dq)
  have p10 : P.nn (K.mul (K.mul (two K) e) (sub K (K.mul (K.add K.one e) (K.add K.one e)) (K.mul S1 Cm))) := P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) he.1) pr
  have p11 : P.nn (K.mul (K.mul e (sub K K.one e)) (K.add (K.add K.one (two K)) e)) := P.nn_mul _ _ (P.nn_mul _ _ he.1 he1)
    (P.nn_add _ _ (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)) he.1)
  have tt := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _
    (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ p1 p2) p3) p4) p5) p5) p6) p7) p8)
    p9a) p9b) p10) p11) p11) he.1) he.1
  show P.nn (sub K (sub K Cx Cy) (sub K (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul d (q3 K P F))) (K.mul (S16 K) e)))
  rw [show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (sub K e (sub K (K.add (K.mul C1 Ca) (K.neg (K.mul S1 Sa))) Cx)) (sub K e (sub K Cy (K.add (K.mul C1 Cb) (K.neg (K.mul S1 Sb)))))) (K.mul C1 (sub K (K.add Ca e) Cb))) (K.mul e (sub K (K.add K.one e) C1))) (K.mul e (sub K K.one e))) (K.mul e (sub K K.one e))) (K.mul S1 (sub K e (sub K (K.mul (two K) (K.mul Cm Sd)) (sub K Sb Sa))))) (K.mul e (sub K (K.add K.one e) S1))) (K.mul (two K) (K.mul (K.mul S1 Cm) (sub K Sd (sub K (K.mul d (q3 K P F)) e))))) (K.mul (two K) (K.mul (K.mul (sub K S1 (hv K P F)) Cm) (K.mul d (q3 K P F))))) (K.mul (two K) (K.mul (K.mul (hv K P F) (sub K Cm (K.mul (hv K P F) (hv K P F)))) (K.mul d (q3 K P F))))) (K.mul (K.mul (two K) e) (sub K (K.mul (K.add K.one e) (K.add K.one e)) (K.mul S1 Cm)))) (K.mul (K.mul e (sub K K.one e)) (K.add (K.add K.one (two K)) e))) (K.mul (K.mul e (sub K K.one e)) (K.add (K.add K.one (two K)) e))) e) e) = (sub K (sub K Cx Cy) (sub K (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul d (q3 K P F))) (K.mul (S16 K) e))) by
    unfold S16 two at *; unfold sub
    lib_lc K [E] [K.neg (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul d (q3 K P F)))]] at tt
  exact tt

end LibCsDecr12

#print axioms LibCsDecr12.nn_of_le
#print axioms LibCsDecr12.q3_nn
#print axioms LibCsDecr12.cs_decr12
