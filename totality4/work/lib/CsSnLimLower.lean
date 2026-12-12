/-
  lib/CsSnLimLower.lean — T46 shared library: lower bounds for the cosine and sine limits near 0
  (ordered field, 1 ≠ 0).
    cs_lim_lower            |x| ≤ d ≤ 1, cs x n → C ⇒ 1 − (3/2) d² − e ≤ C
    sn_lim_lower            |x| ≤ d ≤ 1, sn x n → S ⇒ x − (3/2) d² − e ≤ S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLimNear
import lib.ExpLimPosNear

namespace LibCsSnLimLower
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsSnLimNear
  LibExpLimPosNear

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **cos x ≥ 1 − (3/2) d²** near 0 (up to e). -/
theorem cs_lim_lower {x d C : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e →
      le K P (sub K K.one (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e)) C :=
  fun e he => lower_of_close K P (cs_lim_near K P F h10 hx hd1 hC e he)

include h10 in
/-- **sin x ≥ x − (3/2) d²** near 0 (up to e). -/
theorem sn_lim_lower {x d S : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e →
      le K P (sub K x (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e)) S :=
  fun e he => lower_of_close K P (sn_lim_near K P F h10 hx hd1 hS e he)

end LibCsSnLimLower

#print axioms LibCsSnLimLower.cs_lim_lower
#print axioms LibCsSnLimLower.sn_lim_lower
