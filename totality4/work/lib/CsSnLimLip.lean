/-
  lib/CsSnLimLip.lean — T46 shared library: the cosine and sine limits are 3-Lipschitz on |x| ≤ 1, up to any e > 0
  (ordered field, 1 ≠ 0).
    cs_lim_lip              |x|, |y| ≤ 1, |x − y| ≤ d, cs x n → Cx, cs y n → Cy ⇒ |Cx − Cy| ≤ 3 d + e
    sn_lim_lip              the same for the sine
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLim
import lib.SinCosLip

namespace LibCsSnLimLip
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibCsSnLim LibSinCosLip

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **The cosine limit is 3-Lipschitz.** -/
theorem cs_lim_lip {x y d Cx Cy : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (hCx : SConv K P (kSp K P) (cs K P F x) Cx) (hCy : SConv K P (kSp K P) (cs K P F y) Cy) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul d (K.add K.one (two K))) e) Cx Cy :=
  lim_close K P F (fun n => cs_lip K P F h10 hx hy hd n) hCx hCy

include h10 in
/-- **The sine limit is 3-Lipschitz.** -/
theorem sn_lim_lip {x y d Sx Sy : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul d (K.add K.one (two K))) e) Sx Sy :=
  lim_close K P F (fun n => sn_lip K P F h10 hx hy hd n) hSx hSy

end LibCsSnLimLip

#print axioms LibCsSnLimLip.cs_lim_lip
#print axioms LibCsSnLimLip.sn_lim_lip
