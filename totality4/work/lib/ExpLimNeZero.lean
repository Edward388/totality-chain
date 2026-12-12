/-
  lib/ExpLimNeZero.lean — T46 shared library: the exponential limits are nonzero on |x| ≤ 1
  (Archimedean ordered field, 1 ≠ 0).
    hv_pos                  1/2 > 0
    ne_zero_of_prod_close   |a b − 1| ≤ 1/2 ⇒ a ≠ 0
    exp_lim_ne_zero         es x n → gx, es (−x) n → gm, |x| ≤ 1 ⇒ gx ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpNegLim

namespace LibExpLimNeZero
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibExpNegLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem hv_pos : PosE K P (hv K P F) := ⟨hv_nn K P F h10, fun z => h10 (by
  have e := hv_two K P F h10
  rw [z] at e
  rw [← e]; lib_ring)⟩

include h10 in
theorem ne_zero_of_prod_close {a b : R} (h : Close K P (hv K P F) (K.mul a b) K.one) : a ≠ K.zero := fun z => by
  rw [z] at h
  have t : P.nn (sub K (hv K P F) (sub K K.one (K.mul K.zero b))) := h.2
  have q : sub K (hv K P F) (sub K K.one (K.mul K.zero b)) = K.neg (hv K P F) := by
    have e := hv_hv K P F h10
    unfold sub; lib_lc K [e] [K.one]
  rw [q] at t
  exact (hv_pos K P F h10).2 (F.antisymm _ (hv_nn K P F h10) t)

include h10 in
/-- **The exponential limit is nonzero on |x| ≤ 1.** -/
theorem exp_lim_ne_zero (arch : ∀ x, ∃ n, le K P x (castN K n)) {x gx gm : R} (hx : Close K P K.one x K.zero)
    (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx)
    (hgm : SConv K P (kSp K P) (fun n => es K P F (K.neg x) n) gm) : gx ≠ K.zero :=
  ne_zero_of_prod_close K P F h10 (exp_neg_lim K P F h10 arch hx hgx hgm _ (hv_pos K P F h10))

end LibExpLimNeZero

#print axioms LibExpLimNeZero.hv_pos
#print axioms LibExpLimNeZero.ne_zero_of_prod_close
#print axioms LibExpLimNeZero.exp_lim_ne_zero
