/-
  ns/GridZero.lean — T37 goal NS-CN1c-6 (from the step to the field): if the unclamped target is one explicit step
  y(v)_q = s(v)_q − λ P(v)_q, the grid point of ns/GridAcute has |P(v)_q| ≤ L/λ for every q < m (ns/ScaleBack).
    step_bound  one coordinate
  Lean 4 core plus ns/ScaleBack, ns/GridMap. Proofs by hand.
-/
import ns.ScaleBack
import ns.GridMap

namespace GridZero
open LibRat LibRing GridMap ScaleBack

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **A step of size at most L gives a field value of size at most L/λ.** -/
theorem step_bound (L lam s y p : Q) (hl : ratPos.nn lam) (hl0 : lam ≠ zeroQ) (hy : y = A s (N (M lam p)))
    (h1 : ratPos.nn (A L (N (A y (N s))))) (h2 : ratPos.nn (A L (A y (N s)))) :
    ratPos.nn (A (M L (invQ lam)) (N p)) ∧ ratPos.nn (A (M L (invQ lam)) p) := by
  rw [hy] at h1 h2
  have g1 : ratPos.nn (A L (N (M lam p))) := by
    have e : A L (A (A s (N (M lam p))) (N s)) = A L (N (M lam p)) := by lib_ring
    rw [e] at h2
    exact h2
  have g2 : ratPos.nn (A L (M lam p)) := by
    have e : A L (N (A (A s (N (M lam p))) (N s))) = A L (M lam p) := by lib_ring
    rw [e] at h1
    exact h1
  exact scale_abs L lam p hl hl0 g1 g2

end GridZero

#print axioms GridZero.step_bound
