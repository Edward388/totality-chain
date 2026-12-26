/-
  hodge/HBnStmt5.lean — HODGE cell HB-n on HodgeConjR5: the Hodge clause in the top degree m = n (n the dimension of
  X). A Hodge cycle of degree 2n is a rational combination of fundamental classes; the plan takes for Zs the
  connected pieces of X itself (the equations of X, the triangulation T, the top simplices of T with the complex
  orientation read from the volume form) with the coefficients of γ on them.
  Definitions only. Lean 4 core plus stmt/HodgeConjR5.
-/
import stmt.HodgeConjR5

namespace HBnStmt5
open Open.HodgeF LibRat Open.RQ

/-- HodgeConjR5, Hodge clause, top degree m = n. -/
def HodgeR5mTop : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs →
    ∀ T : Triang, IsTriangS N eqs T → ∀ γ : Chain, HodgeCycle4 N eqs T n γ →
      ∃ Zs : List (ZData × Q), (∀ z, z ∈ Zs → AlgCycle5 N eqs n z.1) ∧ SameClassN N eqs T n γ Zs

/-- The number of d-simplices of K that contain every vertex of f. -/
def facetCount (K : List Simp) (d : Nat) (f : Simp) : Nat :=
  (K.filter (fun s => s.length == d + 1 && f.all (fun v => s.contains v))).length

/-- Step HB-n.1 (the triangulation is a closed pseudomanifold): on a shell triangulation of a smooth projective X of
complex dimension n, every simplex of real dimension 2n - 1 lies in exactly two simplices of dimension 2n. With it a
top-degree cycle has, across each such face, coefficients equal up to the two orientation signs, so it is constant
(up to orientation) on each connected piece of the top simplices; HB-n.2 then reads that constant as the coefficient
of the piece in its fundamental class. -/
def Pseudo2 : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs → ∀ T : Triang, IsTriangS N eqs T →
    ∀ f, f ∈ T.K → f.length = 2 * n → facetCount T.K (2 * n) f = 2

end HBnStmt5

#print axioms HBnStmt5.HodgeR5mTop
#print axioms HBnStmt5.facetCount
#print axioms HBnStmt5.Pseudo2
