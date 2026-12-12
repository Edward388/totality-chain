/-
  lib/CsSnLimBound.lean — T46 shared library: the cosine and sine partial sums and their limits are bounded
  by 3 on |x| ≤ 1 (limits up to any e > 0; ordered field, 1 ≠ 0).
    cs_bound, sn_bound      |cs x n|, |sn x n| ≤ 3
    cs_lim_bound            cs x n → C ⇒ |C| ≤ 3 + e      (sine alike: sn_lim_bound)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimNearOne
import lib.SinCosLip

namespace LibCsSnLimBound
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpBound LibLeibnizTest
  LibSinCosSeries LibCsSnLim LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem cs_bound {x : R} (hx : Close K P K.one x K.zero) (n : Nat) :
    Close K P (K.add K.one (two K)) (cs K P F x n) K.zero :=
  close_mono K P (le_trans K P (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).1 (fsum_cb_le K P F h10 (2 * n)))
    (fsum_close K P _ _ (fun k => sgn_close K P (et_x_bound K P F h10 hx (2 * k)) k) n)

include h10 in
theorem sn_bound {x : R} (hx : Close K P K.one x K.zero) (n : Nat) :
    Close K P (K.add K.one (two K)) (sn K P F x n) K.zero :=
  close_mono K P (le_trans K P (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).2 (fsum_cb_le K P F h10 (2 * n)))
    (fsum_close K P _ _ (fun k => sgn_close K P (et_x_bound K P F h10 hx (2 * k + 1)) k) n)

include h10 in
/-- **The cosine limit is bounded by 3.** -/
theorem cs_lim_bound {x C : R} (hx : Close K P K.one x K.zero) (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → Close K P (K.add (K.add K.one (two K)) e) C K.zero :=
  lim_close K P F (fun n => cs_bound K P F h10 hx n) hC (sconv_const K P K.zero)

include h10 in
/-- **The sine limit is bounded by 3.** -/
theorem sn_lim_bound {x S : R} (hx : Close K P K.one x K.zero) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → Close K P (K.add (K.add K.one (two K)) e) S K.zero :=
  lim_close K P F (fun n => sn_bound K P F h10 hx n) hS (sconv_const K P K.zero)

end LibCsSnLimBound

#print axioms LibCsSnLimBound.cs_bound
#print axioms LibCsSnLimBound.sn_bound
#print axioms LibCsSnLimBound.cs_lim_bound
#print axioms LibCsSnLimBound.sn_lim_bound
