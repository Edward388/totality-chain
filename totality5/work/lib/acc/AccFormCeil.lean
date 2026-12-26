import lib.acc.AccSignFix
/-
  lib/acc/AccFormCeil.lean — T46 shared library, P vs NP cell 5' (round 366, wall W60: ceiling of the form method).
  Every output that depends only on the first n bits is determined by the n unit forms e_i mod 6 (form_ceil): the sum
  of e_i over x is [x_i], and [x_i] mod 6 determines x_i. So the hypothesis of AccSignDag.lin_gen / AccSignFix.lin_fix
  ("determined by s forms mod 6") holds for every target once s ≥ n, and the form method can never give more than
  s ≥ n / 12 − O(1) gates: superlinear lower bounds need another measure (wires, formulas, depth).
    unit, sw_unit, form_ceil
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccFormCeil
open LibMod
open LibAccMod2Affine (sw)
open LibAccSignFix (sw_ind ind6)

/-- the unit form e_i. -/
def unit (i : Nat) (j : Nat) : Nat := cond (Nat.beq j i) 1 0

theorem sw_unit (x : Nat → Bool) (i n : Nat) (h : i < n) : sw (unit i) x n = cond (x i) 1 0 :=
  sw_ind x i n h

/-- **Every output depending on the first n bits is determined by the n unit forms mod 6.** -/
theorem form_ceil (n : Nat) (Out : (Nat → Bool) → Bool) (hext : ∀ x y, (∀ j, j < n → x j = y j) → Out x = Out y) :
    ∀ x y, (∀ i, i < n → md 6 (sw (unit i) x n) = md 6 (sw (unit i) y n)) → Out x = Out y := by
  intro x y h
  apply hext
  intro j hj
  have e := h j hj
  rw [sw_unit x j n hj, sw_unit y j n hj] at e
  exact ind6 _ _ e

end LibAccFormCeil

#print axioms LibAccFormCeil.sw_unit
#print axioms LibAccFormCeil.form_ceil
