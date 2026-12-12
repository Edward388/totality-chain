/-
  lib/ExpLimNearOne2.lean — T46 shared library: second-order bound for the exponential limit near 0,
  up to any e > 0 (ordered field, 1 ≠ 0).
    exp_lim_near_one2       |x| ≤ d ≤ 1, es x n → g ⇒ |g − (1 + x)| ≤ (3/2) d² + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpNearOne2
import lib.ExpLimNearOne

namespace LibExpLimNearOne2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibCsSnLim
  LibExpLimNearOne LibExpNearOne2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **Second-order bound for the exponential limit near 0.** -/
theorem exp_lim_near_one2 {x d g : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hg : SConv K P (kSp K P) (fun n => es K P F x n) g) :
    ∀ e, PosE K P e →
      Close K P (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e) g (K.add K.one x) :=
  lim_close K P F (a := fun n => es K P F x (n + 2)) (fun n => es_near_one2 K P F h10 hx hd1 n)
    (sconv_succ K P (sconv_succ K P hg)) (sconv_const K P _)

end LibExpLimNearOne2

#print axioms LibExpLimNearOne2.exp_lim_near_one2
