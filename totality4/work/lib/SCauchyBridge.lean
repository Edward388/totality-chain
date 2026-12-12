/-
  lib/SCauchyBridge.lean — T46 shared library: the bridge between SConv/SCauchy on kSp and CauchySeq.Cauchy.
    scauchy_cauchy          SCauchy (kSp) x ⇒ Cauchy x
    cauchy_scauchy          Cauchy x ⇒ SCauchy (kSp) x
    sconv_cauchy            x_n → L in kSp ⇒ Cauchy x
  (Products, sums and negatives of Cauchy sequences: CauchyMul.cauchy_mul, CauchySeq.cauchy_add, cauchy_neg.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvSubseq

namespace LibSCauchyBridge
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvSubseq

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem scauchy_cauchy {x : Nat → R} (h : SCauchy K P (kSp K P) x) : Cauchy K P x := h

theorem cauchy_scauchy {x : Nat → R} (h : Cauchy K P x) : SCauchy K P (kSp K P) x := h

include F in
/-- **A convergent sequence in the field is Cauchy.** -/
theorem sconv_cauchy {x : Nat → R} {L : R} (h : SConv K P (kSp K P) x L) : Cauchy K P x :=
  scauchy_cauchy K P (sconv_scauchy K P F (kSp K P) h)

end LibSCauchyBridge

#print axioms LibSCauchyBridge.scauchy_cauchy
#print axioms LibSCauchyBridge.cauchy_scauchy
#print axioms LibSCauchyBridge.sconv_cauchy
