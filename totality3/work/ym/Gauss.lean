/-
  ym/Gauss — T45, H0 (Haar on SU(2) for polynomials), step 1: the Gaussian moment functional and integration by parts.

  Monomials in n variables are exponent lists α. The standard Gaussian moments are
      G(x^α) = Π_i m(α_i),   m(2k) = (2k−1)!!,  m(odd) = 0.
    gm_succ2       m(a+2) = (a+1)·m(a)
    G_ibp          G(x_i · x^α) = α_i · G(x^{α − e_i})     (integration by parts, at the level of monomials)
  A linear functional with Λ(1) = 1 and this rule is G (next step); the rule is preserved by orthogonal substitutions
  (O Oᵀ = I), which gives rotation invariance — and left multiplication by a unit quaternion is orthogonal on ℝ⁴, so
  the normalised sphere functional is the Haar integral of SU(2) on polynomial functions (H0).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Projective

namespace Gauss

open SU2Char

/-- one-dimensional Gaussian moments over ℕ: m(0) = 1, m(1) = 0, m(a+2) = (a+1) m(a) -/
def gm : Nat → Nat
  | 0 => 1
  | 1 => 0
  | a + 2 => (a + 1) * gm a

theorem gm_succ2 (a : Nat) : gm (a + 2) = (a + 1) * gm a := rfl

/-- moments of a monomial -/
def GM : List Nat → Nat
  | [] => 1
  | a :: α => gm a * GM α

/-- raise / lower the i-th exponent -/
def incAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: α => (a + 1) :: α
  | i + 1, a :: α => a :: incAt i α

def decAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: α => (a - 1) :: α
  | i + 1, a :: α => a :: decAt i α

def nthE : Nat → List Nat → Nat
  | _, [] => 0
  | 0, a :: _ => a
  | i + 1, _ :: α => nthE i α

/-- **Integration by parts on monomials:** G(x_i x^α) = α_i · G(x^{α − e_i}). -/
theorem G_ibp : ∀ (i : Nat) (α : List Nat), i < α.length → GM (incAt i α) = nthE i α * GM (decAt i α)
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, a :: α, _ => by
    show gm (a + 1) * GM α = a * (gm (a - 1) * GM α)
    cases a with
    | zero => show 0 * GM α = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
    | succ a =>
      show gm (a + 2) * GM α = (a + 1) * (gm a * GM α)
      rw [gm_succ2]; lib_nat
  | i + 1, a :: α, h => by
    show gm a * GM (incAt i α) = nthE i α * (gm a * GM (decAt i α))
    rw [G_ibp i α (Nat.lt_of_succ_lt_succ h)]; lib_nat

theorem gm_odd : ∀ k, gm (2 * k + 1) = 0
  | 0 => rfl
  | k + 1 => by
    show gm (2 * k + 1 + 2) = 0
    rw [gm_succ2, gm_odd k, Nat.mul_zero]

theorem gm_values : gm 2 = 1 ∧ gm 4 = 3 ∧ gm 6 = 15 ∧ gm 8 = 105 := by decide

end Gauss

#print axioms Gauss.G_ibp
#print axioms Gauss.gm_odd
