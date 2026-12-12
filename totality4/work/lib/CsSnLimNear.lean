/-
  lib/CsSnLimNear.lean — T46 shared library: second-order bounds for the cosine and sine limits near 0,
  up to any e > 0 (ordered field, 1 ≠ 0).
    cs_lim_near             |x| ≤ d ≤ 1, cs x n → C ⇒ |C − 1| ≤ (3/2) d² + e
    sn_lim_near             |x| ≤ d ≤ 1, sn x n → S ⇒ |S − x| ≤ (3/2) d² + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnNearZero
import lib.ExpLimNearOne

namespace LibCsSnLimNear
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsSnLim
  LibExpLimNearOne LibCsSnNearZero

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **cos x = 1 + O(x²)** for the limit. -/
theorem cs_lim_near {x d C : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e →
      Close K P (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e) C K.one :=
  lim_close K P F (a := fun n => cs K P F x (n + 1)) (fun n => cs_near_one K P F h10 hx hd1 n)
    (sconv_succ K P hC) (sconv_const K P K.one)

include h10 in
/-- **sin x = x + O(x²)** for the limit. -/
theorem sn_lim_near {x d S : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e →
      Close K P (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e) S x :=
  lim_close K P F (a := fun n => sn K P F x (n + 1)) (fun n => sn_near_id K P F h10 hx hd1 n)
    (sconv_succ K P hS) (sconv_const K P x)

end LibCsSnLimNear

#print axioms LibCsSnLimNear.cs_lim_near
#print axioms LibCsSnLimNear.sn_lim_near
