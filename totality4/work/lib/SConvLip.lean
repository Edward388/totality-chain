/-
  lib/SConvLip.lean — T46 shared library: Lipschitz maps preserve limits (ordered field, 1 ≠ 0).
    sconv_lip               Lip C h with C > 0, x_n → L ⇒ h(x_n) → h(L)
    sconv_ucts              h uniformly continuous, x_n → L ⇒ h(x_n) → h(L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UCtsLip

namespace LibSConvLip
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUConvComp LibUCtsLip

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem sconv_ucts (h : R → R) (hu : UCts K P h) {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) :
    SConv K P (kSp K P) (fun n => h (x n)) (h L) :=
  sconv_cont K P (kSp K P) (kSp K P) h (ucts_cts K P h hu) hx

include F h10 in
/-- **Lipschitz maps preserve limits.** -/
theorem sconv_lip {C : R} (hC : PosE K P C) (h : R → R) (hl : Lip K P C h) {x : Nat → R} {L : R}
    (hx : SConv K P (kSp K P) x L) : SConv K P (kSp K P) (fun n => h (x n)) (h L) :=
  sconv_ucts K P h (lip_ucts K P F h10 hC h hl) hx

end LibSConvLip

#print axioms LibSConvLip.sconv_ucts
#print axioms LibSConvLip.sconv_lip
