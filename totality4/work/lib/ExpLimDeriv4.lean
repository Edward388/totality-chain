/-
  lib/ExpLimDeriv4.lean — T46 shared library: g(x + h) = g(x)(1 + h) + O(h²) for the exponential limit with
  the explicit bound |g(x)| ≤ 4 (Archimedean ordered field, 1 ≠ 0).
    exp_lim_deriv4          |x| ≤ 1, |h| ≤ d ≤ 1 ⇒ |g(x+h) − g(x)(1 + h)| ≤ e + 4((3/2) d² + e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimDeriv
import lib.ExpLimBound

namespace LibExpLimDeriv4
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibExpLimDeriv
  LibExpLimBound

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **Derivative of the exponential limit**, explicit constant. -/
theorem exp_lim_deriv4 (arch : ∀ x, ∃ n, le K P x (castN K n)) {x h d gx gh gxh : R}
    (hx : Close K P K.one x K.zero) (hh : Close K P d h K.zero) (hd1 : le K P d K.one)
    (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx) (hgh : SConv K P (kSp K P) (fun n => es K P F h n) gh)
    (hgxh : SConv K P (kSp K P) (fun n => es K P F (K.add x h) n) gxh) :
    ∀ e, PosE K P e → Close K P
      (K.add e (K.mul (K.add (K.add K.one (two K)) K.one)
        (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e)))
      gxh (K.mul gx (K.add K.one h)) :=
  exp_lim_deriv K P F h10 arch hx hh hd1 (exp_lim_bound4 K P F h10 hx hgx) hgx hgh hgxh

end LibExpLimDeriv4

#print axioms LibExpLimDeriv4.exp_lim_deriv4
