/-
  lib/CsAddLim.lean — T46 shared library: the cosine addition formula for the limits, up to any e > 0
  (Archimedean ordered field, 1 ≠ 0).
    cs_add_err              |x|, |y| ≤ 1 ⇒ |cs(x+y)(2k+1) − (cs x (2k+1) cs y (2k+1) − sn x (2k) sn y (2k))| ≤ 28 (1/2)^k
    cs_add_lim              cos(x+y) = cos x cos y − sin x sin y for the limits (|x|, |y| ≤ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsAddPartial
import lib.CsSnSqErr
import lib.SConvField
import lib.ExpLimNearOne

namespace LibCsAddLim
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibRowsTail
  LibTailGeom LibCsSnSqCoef LibCsAddPartial LibCsSnSqErr LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- The error constant 28 = 4·3 + 8·2. -/
def D28 : R := K.add (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (two K))

theorem d28_nn : P.nn (D28 K) :=
  P.nn_add _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))
      (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)))
    (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)) (LibGeomCauchy.nn_two K P))
      (LibGeomCauchy.nn_two K P))

include h10 in
theorem cs_add_err {x y : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero) (k : Nat) :
    Close K P (K.mul (D28 K) (LibGeomCauchy.pw K (hv K P F) k))
      (cs K P F (K.add x y) (2 * k + 1))
      (K.add (K.mul (cs K P F x (2 * k + 1)) (cs K P F y (2 * k + 1))) (K.neg (K.mul (sn K P F x (2 * k)) (sn K P F y (2 * k))))) := by
  have c1 := close_neg K P (close_mono K P (tr_odd_le K P F h10 k)
    (tr_bound K P F h10 (u K P F y) (Bm K P F) (u_close K P F h10 hy) (2 * k + 1) (u K P F x) _ (u_close K P F h10 hx)))
  have c2 := close_mono K P (tr_geom_even K P F h10 (two K) (LibGeomCauchy.nn_two K P) k)
    (tr_bound K P F h10 (v K P F y) (Bm K P F) (v_close K P F h10 hy) (2 * k) (v K P F x) _ (v_close K P F h10 hx))
  have c := close_add K P c1 c2
  have e := cs_add_partial K P F h10 x y (2 * k)
  apply close_of_sub K P
  rw [show sub K (cs K P F (K.add x y) (2 * k + 1))
      (K.add (K.mul (cs K P F x (2 * k + 1)) (cs K P F y (2 * k + 1))) (K.neg (K.mul (sn K P F x (2 * k)) (sn K P F y (2 * k)))))
    = K.add (K.neg (tr K (u K P F y) (u K P F x) (2 * k + 1))) (tr K (v K P F y) (v K P F x) (2 * k)) by
      unfold sub; lib_lc K [e] [K.one]]
  rw [show K.add (K.neg K.zero) K.zero = K.zero by lib_ring] at c
  rw [show K.mul (D28 K) (LibGeomCauchy.pw K (hv K P F) k)
    = K.add (K.mul (K.mul (two K) (two K)) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) k)))
        (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k))) by
    unfold D28; lib_ring]
  exact c

include h10 in
/-- **Cosine addition formula** for the limits (approximate form). -/
theorem cs_add_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) {x y Cx Cy Sx Sy Cxy : R}
    (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy)
    (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy)
    (hCxy : SConv K P (kSp K P) (cs K P F (K.add x y)) Cxy) :
    ∀ e, PosE K P e → Close K P e Cxy (K.add (K.mul Cx Cy) (K.neg (K.mul Sx Sy))) := fun e he => by
  have hh := half_pos K P F he
  have ha := LibSConvField.sconv_sub K P F (sconv_succ K P hCxy)
    (LibSConvField.sconv_add K P F (LibSConvField.sconv_mul K P F h10 (sconv_succ K P hCx) (sconv_succ K P hCy))
      (LibSConvField.sconv_neg K P (LibSConvField.sconv_mul K P F h10 hSx hSy)))
  obtain ⟨N1, h1⟩ := ha _ hh
  obtain ⟨N2, h2⟩ := pw_small K P F h10 arch _ (d28_nn K P) hh
  have hm : N1 ≤ 2 * (N1 + N2) := Nat.le_trans (Nat.le_add_right N1 N2) (by show N1 + N2 ≤ 2 * (N1 + N2); lib_nat_le)
  have c1 := h1 _ hm
  have c2 := close_mono K P (h2 (N1 + N2) (Nat.le_add_left N2 N1)) (close_sub K P (cs_add_err K P F h10 hx hy (N1 + N2)))
  have c := close_tri K P (close_symm K P c1) c2
  rw [half_add K P F he] at c
  apply close_of_sub K P
  exact c

end LibCsAddLim

#print axioms LibCsAddLim.d28_nn
#print axioms LibCsAddLim.cs_add_err
#print axioms LibCsAddLim.cs_add_lim
