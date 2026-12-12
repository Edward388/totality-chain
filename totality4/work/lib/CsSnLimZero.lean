/-
  lib/CsSnLimZero.lean — T46 shared library: the cosine and sine limits at 0, up to any e > 0 (ordered field).
    cs_lim_zero             cs 0 n → C ⇒ |C − 1| ≤ e
    sn_lim_zero             sn 0 n → S ⇒ |S| ≤ e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnZero
import lib.ExpLimNearOne

namespace LibCsSnLimZero
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibCsSnZero LibCsSnLim
  LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

include F in
/-- **cos 0 = 1** for the limit. -/
theorem cs_lim_zero {C : R} (hC : SConv K P (kSp K P) (cs K P F K.zero) C) :
    ∀ e, PosE K P e → Close K P (K.add K.zero e) C K.one :=
  lim_close K P F (fun n => by rw [cs_zero K P F n]; exact close_refl K P P.nn_zero _)
    (sconv_succ K P hC) (sconv_const K P K.one)

include F in
/-- **sin 0 = 0** for the limit. -/
theorem sn_lim_zero {S : R} (hS : SConv K P (kSp K P) (sn K P F K.zero) S) :
    ∀ e, PosE K P e → Close K P (K.add K.zero e) S K.zero :=
  lim_close K P F (fun n => by rw [sn_zero K P F n]; exact close_refl K P P.nn_zero _) hS (sconv_const K P K.zero)

end LibCsSnLimZero

#print axioms LibCsSnLimZero.cs_lim_zero
#print axioms LibCsSnLimZero.sn_lim_zero
