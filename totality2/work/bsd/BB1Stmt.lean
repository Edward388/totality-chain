/-
  bsd/BB1Stmt.lean — BSD cell BB-1 (analytic continuation of L), path (3) CM curves, first step: for the curve
  E32 : y^2 = x^3 - x (conductor 32, complex multiplication by Z[i]) the Frobenius traces vanish at the inert primes,
      a_p(E32) = 0 for every prime p = 3 (mod 4)                                         (Ap32Inert),
  the first half of the Hecke-character description of L(E32, s) (Deuring): a_p = 0 for p inert in Q(i) and
  a_p = pi + conj(pi) for p = pi conj(pi) split, which gives L(E32, s) = L(psi, s) for a Hecke character psi of Q(i)
  and with it the continuation and the functional equation. Plan: x -> -x changes x^3 - x into its negative and -1
  is not a square mod p, so for each pair {x, -x} with x^3 - x != 0 exactly one value is a square, with two roots
  y; the three roots of x^3 - x give one point each; the affine count is p.
  The definitions, and the first cases p = 3, 7, 11, 19, 23 by computation (rfl). Lean 4 core plus stmt/bsdf/Curve.
-/
import stmt.bsdf.Curve

namespace BB1Stmt
open Open.BSDF

/-- y^2 = x^3 - x. -/
def e32 : WCurve := { a1 := 0, a2 := 0, a3 := 0, a4 := -1, a6 := 0 }

/-- a_p(E32) = 0 for every prime p = 3 (mod 4). -/
def Ap32Inert : Prop := ∀ p, Prime p → p % 4 = 3 → ap e32 p = 0

set_option maxRecDepth 100000 in
theorem ap32_3 : ap e32 3 = 0 := rfl
set_option maxRecDepth 100000 in
theorem ap32_7 : ap e32 7 = 0 := rfl
set_option maxRecDepth 100000 in
theorem ap32_11 : ap e32 11 = 0 := rfl
set_option maxRecDepth 100000 in
theorem ap32_19 : ap e32 19 = 0 := rfl
set_option maxRecDepth 100000 in
theorem ap32_23 : ap e32 23 = 0 := rfl

end BB1Stmt

#print axioms BB1Stmt.e32
#print axioms BB1Stmt.Ap32Inert
#print axioms BB1Stmt.ap32_3
#print axioms BB1Stmt.ap32_7
#print axioms BB1Stmt.ap32_11
#print axioms BB1Stmt.ap32_19
#print axioms BB1Stmt.ap32_23
