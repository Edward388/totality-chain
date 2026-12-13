/-
  ns/StepLip.lean — T37 goal NS-CN1c-6 (the neighbour condition from a Lipschitz field): for the explicit step
  y = s − λp, if |s − s'| ≤ h and |p − p'| ≤ Lp then |y − y'| ≤ h + λ·Lp (λ ≥ 0), coordinate by coordinate; this is
  the hypothesis hy of ns/GridAcute with dY = h + λLp.
    step_lip    the statement
  Lean 4 core plus lib/RatField. Proofs by hand.
-/
import lib.RatField

namespace StepLip
open LibRat LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_of_eq' {x y : Q} (h : ratPos.nn x) (e : x = y) : ratPos.nn y := by
  rw [← e]
  exact h

/-- **The step is Lipschitz with constant h + λLp.** -/
theorem step_lip (h lam Lp s s' p p' : Q) (hl : ratPos.nn lam)
    (hs1 : ratPos.nn (A h (N (A s (N s'))))) (hs2 : ratPos.nn (A h (A s (N s'))))
    (hp1 : ratPos.nn (A Lp (N (A p (N p'))))) (hp2 : ratPos.nn (A Lp (A p (N p')))) :
    ratPos.nn (A (A h (M lam Lp)) (A (A s (N (M lam p))) (N (A s' (N (M lam p'))))))
      ∧ ratPos.nn (A (A h (M lam Lp)) (N (A (A s (N (M lam p))) (N (A s' (N (M lam p'))))))) := by
  refine ⟨?_, ?_⟩
  · exact nn_of_eq' (ratPos.nn_add _ _ hs2 (ratPos.nn_mul _ _ hl hp1)) (by lib_ring)
  · exact nn_of_eq' (ratPos.nn_add _ _ hs1 (ratPos.nn_mul _ _ hl hp2)) (by lib_ring)

end StepLip

#print axioms StepLip.nn_of_eq'
#print axioms StepLip.step_lip
