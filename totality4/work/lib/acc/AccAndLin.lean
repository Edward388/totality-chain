/-
  lib/acc/AccAndLin.lean — T46 shared library (P vs NP cell 5' round 1713, benchmark). With the zero test of ACC gates,
  the AND of R inputs is two layers of AccG gates with 2R wires: R one-input zero tests give the negated inputs and one
  zero test on their sum gives the AND (and_lin, and_acc). Since a width-5 instance with only the edges 0 -> 0 is the
  AND of its layer bits, AND lower bounds for programs over solvable groups (Barrington-Straubing-Therien 1990, Thm 9)
  do not transfer to the AccG model of S5: the zero test already makes AND linear.
    notL, andL, inv_gate, all_of, and_lin, and_acc (allB, allB_spec from LibAccWin5)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkFun
import lib.acc.AccWin5

namespace LibAccAndLin
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG AccG)
open LibAccBlkFun (gs_zero gs_zero_of)
open LibAccWin5 (allB allB_spec)


/-- R one-input zero tests (negations). -/
def notL (R : Nat) : Lay := (R, fun i t => cond (Nat.beq i t) 1 0, fun _ s => cond (Nat.beq s 0) 1 0)

/-- one zero test on the sum of the negations. -/
def andL (R : Nat) : Lay := (R, fun _ _ => 1, fun _ s => cond (Nat.beq s 0) 1 0)

theorem inv_gate (x : Nat → Bool) (R i : Nat) (hi : i < R) :
    layG R (fun i t => cond (Nat.beq i t) 1 0) (fun _ s => cond (Nat.beq s 0) 1 0) (fun t => bI (x t)) i = bI (!x i) := by
  show cond (Nat.beq (gsum (fun t => cond (Nat.beq i t) 1 0 * bI (x t)) R) 0) 1 0 = _
  rw [LibAccBlkFun.gs_one _ i R (fun s _ hs => by
      show cond (Nat.beq i s) 1 0 * bI (x s) = 0
      rw [LibAccW5Mask.beq_ne (fun e => hs e.symm)]; exact Nat.zero_mul _) hi]
  show cond (Nat.beq (cond (Nat.beq i i) 1 0 * bI (x i)) 0) 1 0 = _
  rw [LibAccW5Mask.beq_self, show cond true 1 0 = 1 from rfl, Nat.one_mul]
  cases x i <;> rfl

theorem all_of (x : Nat → Bool) : ∀ R, (∀ t, t < R → x t = true) → allB x R = true
  | 0, _ => rfl
  | R + 1, h => by
    show (allB x R && x R) = true
    rw [all_of x R (fun t ht => h t (Nat.lt_succ_of_lt ht)), h R (Nat.lt_succ_self R)]; rfl

/-- **AND is linear with zero tests.** -/
theorem and_lin (x : Nat → Bool) (R i : Nat) : upG [notL R, andL R] (fun t => bI (x t)) i = bI (allB x R) := by
  show cond (Nat.beq (gsum (fun p => 1 * layG R (fun i t => cond (Nat.beq i t) 1 0) (fun _ s => cond (Nat.beq s 0) 1 0)
      (fun t => bI (x t)) p) R) 0) 1 0 = _
  rw [gsum_congr _ (fun p => bI (!x p)) R (fun p hp => by rw [Nat.one_mul, inv_gate x R p hp])]
  cases e : allB x R with
  | true =>
    rw [gs_zero_of _ R (fun t ht => by rw [allB_spec x R e t ht]; rfl)]; rfl
  | false =>
    cases e2 : Nat.beq (gsum (fun p => bI (!x p)) R) 0 with
    | false => rfl
    | true =>
      have z := gs_zero _ R (Nat.eq_of_beq_eq_true e2)
      rw [all_of x R (fun t ht => by
        have a := z t ht
        revert a
        cases x t
        · intro a; exact Nat.noConfusion a
        · intro _; rfl)] at e
      exact Bool.noConfusion e

/-- both layers are AccG M gates for every M. -/
theorem and_acc (M : Nat) : AccG M (fun s => cond (Nat.beq s 0) 1 0) :=
  ⟨fun _ z => cond z 1 0, fun _ => rfl⟩

end LibAccAndLin

#print axioms LibAccAndLin.inv_gate
#print axioms LibAccAndLin.all_of
#print axioms LibAccAndLin.and_lin
#print axioms LibAccAndLin.and_acc
