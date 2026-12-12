/-
  lib/CsSnLimSub.lean — T46 shared library: the subtraction formulas for the cosine and sine limits,
  |x|, |y| ≤ 1, up to any e > 0 (Archimedean ordered field, 1 ≠ 0).
    cs_conv_neg, sn_conv_neg  cs y n → C ⇒ cs (−y) n → C;  sn y n → S ⇒ sn (−y) n → −S
    cs_sub_lim              cos(x − y) = cos x cos y + sin x sin y
    sn_sub_lim              sin(x − y) = sin x cos y − cos x sin y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnAddLim
import lib.CsSnSym
import lib.ExpNegLim

namespace LibCsSnLimSub
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibCsSnSym LibCsAddLim LibSnAddLim
  LibExpNegLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem cs_conv_neg {y C : R} (h : SConv K P (kSp K P) (cs K P F y) C) : SConv K P (kSp K P) (cs K P F (K.neg y)) C :=
  fun e he => by
    obtain ⟨N, hN⟩ := h e he
    exact ⟨N, fun n hn => by show Close K P e (cs K P F (K.neg y) n) C; rw [cs_neg K P F y n]; exact hN n hn⟩

theorem sn_conv_neg {y S : R} (h : SConv K P (kSp K P) (sn K P F y) S) :
    SConv K P (kSp K P) (sn K P F (K.neg y)) (K.neg S) := fun e he => by
  obtain ⟨N, hN⟩ := LibSConvField.sconv_neg K P h e he
  exact ⟨N, fun n hn => by show Close K P e (sn K P F (K.neg y) n) (K.neg S); rw [sn_neg K P F y n]; exact hN n hn⟩

include h10 in
/-- **cos(x − y) = cos x cos y + sin x sin y** for the limits. -/
theorem cs_sub_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) {x y Cx Cy Sx Sy C : R}
    (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy)
    (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy)
    (hC : SConv K P (kSp K P) (cs K P F (K.add x (K.neg y))) C) :
    ∀ e, PosE K P e → Close K P e C (K.add (K.mul Cx Cy) (K.mul Sx Sy)) := fun e he => by
  have t := cs_add_lim K P F h10 arch hx (close_neg_one K P hy) hCx (cs_conv_neg K P F hCy) hSx (sn_conv_neg K P F hSy) hC e he
  rw [show K.add (K.mul Cx Cy) (K.neg (K.mul Sx (K.neg Sy))) = K.add (K.mul Cx Cy) (K.mul Sx Sy) by lib_ring] at t
  exact t

include h10 in
/-- **sin(x − y) = sin x cos y − cos x sin y** for the limits. -/
theorem sn_sub_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) {x y Cx Cy Sx Sy S : R}
    (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy)
    (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy)
    (hS : SConv K P (kSp K P) (sn K P F (K.add x (K.neg y))) S) :
    ∀ e, PosE K P e → Close K P e S (K.add (K.mul Sx Cy) (K.neg (K.mul Cx Sy))) := fun e he => by
  have t := sn_add_lim K P F h10 arch hx (close_neg_one K P hy) hCx (cs_conv_neg K P F hCy) hSx (sn_conv_neg K P F hSy) hS e he
  rw [show K.add (K.mul Cx (K.neg Sy)) (K.mul Sx Cy) = K.add (K.mul Sx Cy) (K.neg (K.mul Cx Sy)) by lib_ring] at t
  exact t

end LibCsSnLimSub

#print axioms LibCsSnLimSub.cs_conv_neg
#print axioms LibCsSnLimSub.sn_conv_neg
#print axioms LibCsSnLimSub.cs_sub_lim
#print axioms LibCsSnLimSub.sn_sub_lim
