/-
  lib/acc/AccEwPad.lean — T46 shared library, P vs NP cell 4 (A3-EW): two attacks on the NP block (np_block of
  AccEwFrame), each as an exact statement.
    (A1) padding: give the SAT algorithm ℓ' = L^q inputs (L = log S), so that the applicability (log S)^q ≤ ℓ'
         holds with p = 1. Its search costs 2^(ℓ' − L) (savings L), against the budget 2^ℓ of the hierarchy step
         (ℓ = c·a, a = log n). pad_cost: c < a ≤ L, 2 ≤ q ⇒ ℓ + L ≤ ℓ', i.e. ℓ ≤ ℓ' − L: the padded search costs
         at least the whole budget, so padding alone gains nothing.
    (A2) linear regime (the Murray–Williams Thm 1.4 form): ask for circuits of size 2^(ε·ℓ) instead of 2^(ℓ^ε).
         np_linear_ok: in the NP setting (ℓ = c·a, log S = K·a) the linear condition q·log S ≤ p·ℓ holds once
         K·q ≤ c·p. LinSat p q g is the algorithm statement this regime needs (target of the cell-3 side):
         a check circuit with q·log S ≤ p·ℓ is decided with count · 2^(g ℓ) ≤ 2^ℓ; lin_applies feeds it the NP
         setting at every length.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwFrame

namespace LibAccEwPad
open LibAccEwParam

/-- **(A1) the padded search costs at least the budget.** -/
theorem pad_cost (L a c q : Nat) (hq : 2 ≤ q) (hc : c < a) (hL : a ≤ L) : c * a + L ≤ L ^ q := by
  have hL1 : 1 ≤ L := Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le c) hc) hL
  have h1 : c * a + L ≤ c * L + L := Nat.add_le_add_right (Nat.mul_le_mul_left c hL) L
  have h2 : c * L + L = (c + 1) * L := by lib_nat
  have h3 : (c + 1) * L ≤ L * L := Nat.mul_le_mul_right L (Nat.le_trans hc hL)
  have h4 : L * L ≤ L ^ q := by
    have e : L ^ 2 = L * L := by
      show 1 * L * L = L * L
      rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_eq e.symm) (pow_le_exp hL1 hq)
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) (Nat.le_trans h3 h4))

/-- **(A2) the linear condition holds in the NP setting.** -/
theorem np_linear_ok (K c a p q : Nat) (h : K * q ≤ c * p) : q * (K * a) ≤ p * (c * a) := by
  have e1 : q * (K * a) = K * q * a := by lib_nat
  have e2 : p * (c * a) = c * p * a := by lib_nat
  rw [e1, e2]
  exact Nat.mul_le_mul_right a h

/-- the algorithm statement of the linear regime: whenever q·log S ≤ p·ℓ, the step count of the check on ℓ inputs
    saves the factor 2^(g ℓ): count · 2^(g ℓ) ≤ 2^ℓ. -/
def LinSat (p q : Nat) (g : Nat → Nat) (count : Nat → Nat → Nat) : Prop :=
  ∀ ell logS : Nat, q * logS ≤ p * ell → count ell logS * 2 ^ g ell ≤ 2 ^ ell

/-- **A LinSat solver feeds the NP setting at every length** (no failure as in np_block). -/
theorem lin_applies (K c p q : Nat) (h : K * q ≤ c * p) (g : Nat → Nat) (count : Nat → Nat → Nat)
    (hS : LinSat p q g count) (a : Nat) : count (c * a) (K * a) * 2 ^ g (c * a) ≤ 2 ^ (c * a) :=
  hS (c * a) (K * a) (np_linear_ok K c a p q h)

end LibAccEwPad

#print axioms LibAccEwPad.pad_cost
#print axioms LibAccEwPad.np_linear_ok
#print axioms LibAccEwPad.lin_applies
