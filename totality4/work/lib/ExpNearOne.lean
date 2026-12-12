/-
  lib/ExpNearOne.lean — T46 shared library: the exponential partial sums are close to 1 near 0
  (ordered field, 1 ≠ 0).
    es_near_one             |x| ≤ d ≤ 1 ⇒ |Σ_{k≤n} x^k/k! − 1| ≤ 3 d
  (ExpLip.es_lip with y = 0 and ExpZero.es_zero.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLip
import lib.ExpZero

namespace LibExpNearOne
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibExpBound LibExpLip LibExpZero

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
/-- **|exp-partial-sum(x) − 1| ≤ 3 |x|** on |x| ≤ 1. -/
theorem es_near_one {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (n : Nat) :
    Close K P (K.mul d (K.add K.one (two K))) (es K P F x (n + 1)) K.one := by
  have hx1 : Close K P K.one x K.zero := close_mono K P hd1 hx
  have c := es_lip K P F h10 hx1 (close_refl K P (LibOF.nn_one K P) K.zero) hx (n + 1)
  rw [es_zero K P F n] at c
  exact c

end LibExpNearOne

#print axioms LibExpNearOne.es_near_one
