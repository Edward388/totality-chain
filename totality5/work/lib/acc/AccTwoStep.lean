/-
  lib/acc/AccTwoStep.lean — T46 shared library, P vs NP cell 5' (round 1213, W66zs2).
  two_step: for any depth-2 circuit of standard MOD_6 gates with any top phi computing the second count bit, two
  inputs whose counts of ones differ by exactly 2 get opposite top values (C(c+2,2) = C(c,2) + 2c + 1, par_ch2_two),
  so their gate counts differ (two_step_ne). par_dbl.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymSub
namespace LibAccTwoStep
open LibAccB2Walsh (par cntB par_add)
open LibAccXm6W (cntGW)
open LibAccXm6Sep (ch2)
open LibAccE2Polar (e2)

theorem par_dbl : ∀ c : Nat, par (c + c) = false
  | 0 => rfl
  | c + 1 => by
    show par (c + 1 + c + 1) = false
    rw [show c + 1 + c + 1 = (c + c) + 1 + 1 by generalize c = k; lib_nat]
    show (!!par (c + c)) = false
    rw [par_dbl c]; rfl

/-- Two more ones flip the second count bit: C(c+2,2) = C(c,2) + 2c + 1. -/
theorem par_ch2_two (c : Nat) : par (ch2 (c + 2)) = !par (ch2 c) := by
  show par (ch2 c + c + (c + 1)) = !par (ch2 c)
  rw [show ch2 c + c + (c + 1) = ch2 c + (c + c) + 1 by generalize ch2 c = a; generalize c = k; lib_nat]
  show (!par (ch2 c + (c + c))) = !par (ch2 c)
  rw [par_add, par_dbl]; cases par (ch2 c) <;> rfl

/-- **two_step (W66zs2).** For any depth-2 circuit of standard MOD_6 gates G with any top phi computing the second
    count bit, two inputs x, y whose counts of ones differ by exactly 2 get different top values. -/
theorem two_step (n : Nat) (G : List (List Nat × Nat)) (φ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) (h2 : cntB y = cntB x + 2) : φ (cntGW G y) = !φ (cntGW G x) := by
  rw [hc x hx, hc y hy]
  show par (ch2 (cntB y)) = !par (ch2 (cntB x))
  rw [h2, par_ch2_two]

/-- In particular the gate counts differ. -/
theorem two_step_ne (n : Nat) (G : List (List Nat × Nat)) (φ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) (h2 : cntB y = cntB x + 2) : cntGW G y ≠ cntGW G x := fun e => by
  have t := two_step n G φ hc x y hx hy h2
  rw [e] at t
  cases h : φ (cntGW G x) <;> rw [h] at t <;> exact Bool.noConfusion t

end LibAccTwoStep

#print axioms LibAccTwoStep.two_step
#print axioms LibAccTwoStep.two_step_ne
#print axioms LibAccTwoStep.par_ch2_two
#print axioms LibAccTwoStep.par_dbl
