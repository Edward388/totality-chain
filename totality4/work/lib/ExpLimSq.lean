/-
  lib/ExpLimSq.lean — T46 shared library: the doubling formula g(2x) = g(x)² for the exponential limits,
  |x| ≤ 1, up to any e > 0 (Archimedean ordered field, 1 ≠ 0).
    exp_lim_sq              es x n → g, es (2x) n → g2 ⇒ |g² − g2| ≤ e for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpMulLim

namespace LibExpLimSq
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpMulLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem two_mul_eq (x : R) : K.mul (two K) x = K.add x x := by unfold two; lib_ring

include h10 in
/-- **Doubling formula** for the exponential limit (approximate form). -/
theorem exp_lim_sq (arch : ∀ x, ∃ n, le K P x (castN K n)) {x g g2 : R} (hx : Close K P K.one x K.zero)
    (hg : SConv K P (kSp K P) (fun n => es K P F x n) g)
    (hg2 : SConv K P (kSp K P) (fun n => es K P F (K.mul (two K) x) n) g2) :
    ∀ e, PosE K P e → Close K P e (K.mul g g) g2 := by
  rw [two_mul_eq K x] at hg2
  exact exp_mul_lim K P F h10 arch hx hx hg hg hg2

end LibExpLimSq

#print axioms LibExpLimSq.two_mul_eq
#print axioms LibExpLimSq.exp_lim_sq
