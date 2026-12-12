/-
  lib/SConvCx.lean — T46 shared library: limits of complex sequences (CxMetric.cxSp), 1 ≠ 0.
    sconv_cx_add            Z_n → z, W_n → w ⇒ Z_n + W_n → z + w
    sconv_cx_neg            Z_n → z ⇒ −Z_n → −z
    sconv_cx_mul            Z_n → z, W_n → w ⇒ Z_n W_n → z w
    sconv_cx_conj           Z_n → z ⇒ conj Z_n → conj z
  Componentwise through CxMetric.sconv_cx and the real limit rules CRealLim.conv_add/conv_neg, CRealLimMul.conv_mul.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxMetric
import lib.CRealLimMul

namespace LibSConvCx
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim LibCRealLimMul LibMetricTop LibSeqCont LibCxReal LibCxMetric

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem sconv_cx_add {Z W : Nat → Cx K P} {z w : Cx K P} (hZ : SConv K P (cxSp K P F) Z z) (hW : SConv K P (cxSp K P F) W w) :
    SConv K P (cxSp K P F) (fun n => (cxR K P F h10).add (Z n) (W n)) ((cxR K P F h10).add z w) := by
  have a := (sconv_cx K P F Z z).1 hZ
  have b := (sconv_cx K P F W w).1 hW
  exact (sconv_cx K P F _ _).2 ⟨conv_add K P F h10 a.1 b.1, conv_add K P F h10 a.2 b.2⟩

include h10 in
theorem sconv_cx_neg {Z : Nat → Cx K P} {z : Cx K P} (hZ : SConv K P (cxSp K P F) Z z) :
    SConv K P (cxSp K P F) (fun n => (cxR K P F h10).neg (Z n)) ((cxR K P F h10).neg z) := by
  have a := (sconv_cx K P F Z z).1 hZ
  exact (sconv_cx K P F _ _).2 ⟨conv_neg K P F h10 a.1, conv_neg K P F h10 a.2⟩

include h10 in
/-- **Limit of a product of complex sequences.** -/
theorem sconv_cx_mul {Z W : Nat → Cx K P} {z w : Cx K P} (hZ : SConv K P (cxSp K P F) Z z) (hW : SConv K P (cxSp K P F) W w) :
    SConv K P (cxSp K P F) (fun n => (cxR K P F h10).mul (Z n) (W n)) ((cxR K P F h10).mul z w) := by
  have a := (sconv_cx K P F Z z).1 hZ
  have b := (sconv_cx K P F W w).1 hW
  exact (sconv_cx K P F _ _).2
    ⟨conv_add K P F h10 (conv_mul K P F h10 a.1 b.1) (conv_neg K P F h10 (conv_mul K P F h10 a.2 b.2)),
     conv_add K P F h10 (conv_mul K P F h10 a.1 b.2) (conv_mul K P F h10 a.2 b.1)⟩

include h10 in
theorem sconv_cx_conj {Z : Nat → Cx K P} {z : Cx K P} (hZ : SConv K P (cxSp K P F) Z z) :
    SConv K P (cxSp K P F) (fun n => ((Z n).1, (crR K P F h10).neg (Z n).2)) (z.1, (crR K P F h10).neg z.2) := by
  have a := (sconv_cx K P F Z z).1 hZ
  exact (sconv_cx K P F _ _).2 ⟨a.1, conv_neg K P F h10 a.2⟩

end LibSConvCx

#print axioms LibSConvCx.sconv_cx_add
#print axioms LibSConvCx.sconv_cx_neg
#print axioms LibSConvCx.sconv_cx_mul
#print axioms LibSConvCx.sconv_cx_conj
