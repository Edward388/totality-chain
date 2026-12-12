/-
  lib/ExpLimPosNear.lean — T46 shared library: a lower bound for the exponential limit near 0
  (ordered field, 1 ≠ 0).
    lower_of_close          |a − b| ≤ c ⇒ b − c ≤ a
    exp_lim_lower           |x| ≤ d ≤ 1, es x n → g ⇒ 1 − 3d − e ≤ g for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimNearOne

namespace LibExpLimPosNear
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem lower_of_close {a b c : R} (h : Close K P c a b) : le K P (sub K b c) a := by
  have t := h.2
  show P.nn (sub K a (sub K b c))
  rw [show sub K a (sub K b c) = sub K c (sub K b a) by unfold sub; lib_ring]
  exact t

include h10 in
/-- **Lower bound for the exponential limit near 0.** -/
theorem exp_lim_lower {x d g : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hg : SConv K P (kSp K P) (fun n => es K P F x n) g) :
    ∀ e, PosE K P e → le K P (sub K K.one (K.add (K.mul d (K.add K.one (two K))) e)) g := fun e he =>
  lower_of_close K P (exp_lim_near_one K P F h10 hx hd1 hg e he)

end LibExpLimPosNear

#print axioms LibExpLimPosNear.lower_of_close
#print axioms LibExpLimPosNear.exp_lim_lower
