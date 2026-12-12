/-
  lib/ExpLimDeriv.lean — T46 shared library: the exponential limit is its own derivative, in the form
  g(x + h) = g(x)(1 + h) + O(h²) (Archimedean ordered field, 1 ≠ 0).
    exp_lim_deriv           |x| ≤ 1, |h| ≤ d ≤ 1, |g(x)| ≤ B, es x → gx, es h → gh, es (x+h) → gxh ⇒
                            |gxh − gx (1 + h)| ≤ e + B ((3/2) d² + e) for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimNearOne2
import lib.ExpMulLim

namespace LibExpLimDeriv
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibExpMulLim
  LibExpLimNearOne2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **The exponential limit is its own derivative** (second-order remainder). -/
theorem exp_lim_deriv (arch : ∀ x, ∃ n, le K P x (castN K n)) {x h d B gx gh gxh : R}
    (hx : Close K P K.one x K.zero) (hh : Close K P d h K.zero) (hd1 : le K P d K.one) (hB : Close K P B gx K.zero)
    (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx) (hgh : SConv K P (kSp K P) (fun n => es K P F h n) gh)
    (hgxh : SConv K P (kSp K P) (fun n => es K P F (K.add x h) n) gxh) :
    ∀ e, PosE K P e → Close K P
      (K.add e (K.mul B (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e)))
      gxh (K.mul gx (K.add K.one h)) := fun e he => by
  have c1 := exp_mul_lim K P F h10 arch hx (close_mono K P hd1 hh) hgx hgh hgxh e he
  have c2 := exp_lim_near_one2 K P F h10 hh hd1 hgh e he
  have c3 := close_mul K P F h10 hB (close_sub K P c2)
  have c3' : Close K P (K.mul B (K.add (K.mul (K.mul (K.mul d d) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e))
      (K.mul gx gh) (K.mul gx (K.add K.one h)) := by
    apply close_of_sub K P
    rw [show sub K (K.mul gx gh) (K.mul gx (K.add K.one h)) = K.mul gx (sub K gh (K.add K.one h)) by unfold sub; lib_ring]
    exact c3
  exact close_tri K P (close_symm K P c1) c3'

end LibExpLimDeriv

#print axioms LibExpLimDeriv.exp_lim_deriv
