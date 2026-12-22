/-
  hodge/HB0Stmt.lean — HODGE cell HB-0 of the attack plan on the main statement: HodgeConjR4 in degree 0.
  For every smooth projective X, every triangulation T of X staying away from 0 and every rational Hodge cycle γ of
  degree 0 (a rational 0-cycle Σ q_v v of T), there are algebraic cycles of dimension 0 (points of X, AlgCycle4) with
  rational coefficients having the same periods as γ against every closed basic 0-form. This is the Hodge clause of
  stmt/HodgeConjR4 for m = 0; the plan (HODGE_MAP, HB-0) takes for Zs the points σ_v(·) of the vertices of γ with the
  coefficients of γ, whose nets are the nets of γ term by term.
  Definitions only. Lean 4 core plus stmt/HodgeConjR4.
-/
import stmt.HodgeConjR4

namespace HB0Stmt
open Open.HodgeF LibRat Open.RQ

/-- HodgeConjR4, Hodge clause, degree 0. -/
def HodgeR4m0 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ∀ T : Triang, IsTriangS N eqs T → ∀ γ : Chain, HodgeCycle3 N eqs T 0 γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle4 N eqs 0 z.1) ∧ SameClassN N eqs T 0 γ Zs

end HB0Stmt

#print axioms HB0Stmt.HodgeR4m0
