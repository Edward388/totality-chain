/-
  hodge/HB0Stmt5.lean — HODGE cell HB-0 on the corrected statement HodgeConjR5 (plain boundary): the Hodge clause in
  degree 0. Every rational 0-chain of T is a Hodge cycle of degree 0 (F¹ has no 0-forms); the plan takes for Zs the
  points σ_v of the vertices of γ (point varieties: eqs plus the 2×2 minors z_i p_j − z_j p_i, triangulated by the
  single simplex σ_v, sign +) with the coefficients of γ, whose nets are the nets of γ term by term.
  (hodge/HB0Stmt is the same cell on HodgeConjR4, where it fails for disconnected X: see stmt/HodgeConjR5.)
  Definitions only. Lean 4 core plus stmt/HodgeConjR5.
-/
import stmt.HodgeConjR5

namespace HB0Stmt5
open Open.HodgeF LibRat Open.RQ

/-- HodgeConjR5, Hodge clause, degree 0. -/
def HodgeR5m0 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ∀ T : Triang, IsTriangS N eqs T → ∀ γ : Chain, HodgeCycle4 N eqs T 0 γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle5 N eqs 0 z.1) ∧ SameClassN N eqs T 0 γ Zs

end HB0Stmt5

#print axioms HB0Stmt5.HodgeR5m0
