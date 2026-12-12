/-
  bsd/KIExpr.lean — BSD goal T39F-E1c-1d (third piece): integer expressions in the curve coefficients, evaluated in
  ℤ and in ℚ[t]/(g). The coefficients of the addition-law tuples are integer polynomials in a₁, …, a₆; an expression
  tree IE records such a polynomial, evI evaluates it in ℤ, evK in kRing (constants by castZ, variables by kofIntK),
  and kofIntK commutes with evaluation:
    ev_hom    kofIntK (evI ρ e) = evK ρ e
  so the integer coefficient of a tuple entry becomes a ring expression that lib_ring compares with a certificate.
  Lean 4 core plus bsd/KInt. Proofs by hand.
-/
import bsd.KInt

namespace KIExpr
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

/-- Integer expressions: constants, variables, sums, products. -/
inductive IE where
  | c : Int → IE
  | v : Nat → IE
  | add : IE → IE → IE
  | mul : IE → IE → IE

/-- Evaluation in ℤ. -/
def evI (ρ : Nat → Int) : IE → Int
  | .c k => k
  | .v i => ρ i
  | .add a b => evI ρ a + evI ρ b
  | .mul a b => evI ρ a * evI ρ b

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- Evaluation in kRing: constants by castZ, variables by kofIntK. -/
def evK (ρ : Nat → Int) : IE → Kt g
  | .c k => castZ (kRing g n hg hg1) k
  | .v i => kofIntK g n hg hg1 (ρ i)
  | .add a b => (kRing g n hg hg1).add (evK ρ a) (evK ρ b)
  | .mul a b => (kRing g n hg hg1).mul (evK ρ a) (evK ρ b)

/-- **kofIntK commutes with evaluation.** -/
theorem ev_hom (ρ : Nat → Int) : ∀ e : IE, kofIntK g n hg hg1 (evI ρ e) = evK g n hg hg1 ρ e
  | .c k => kofIntK_castZ g n hg hg1 k
  | .v _ => rfl
  | .add a b => by
    show kofIntK g n hg hg1 (evI ρ a + evI ρ b) = (kRing g n hg hg1).add (evK g n hg hg1 ρ a) (evK g n hg hg1 ρ b)
    rw [kofIntK_add, ev_hom ρ a, ev_hom ρ b]
  | .mul a b => by
    show kofIntK g n hg hg1 (evI ρ a * evI ρ b) = (kRing g n hg hg1).mul (evK g n hg hg1 ρ a) (evK g n hg hg1 ρ b)
    rw [kofIntK_mul, ev_hom ρ a, ev_hom ρ b]

end

end KIExpr

#print axioms KIExpr.evI
#print axioms KIExpr.evK
#print axioms KIExpr.ev_hom
