/-
  lib/acc/AccW65Full.lean — T46 shared library, P vs NP cell 5' (round 867). **Open statement for route R1 of W65 (not a
  proof).** fullW: every weight of the first t gates on the first n positions is in {1, 2, 4, 5} (each gate reads all
  inputs). W65full (open): there is c with n <= c t whenever t such full-support MOD_6 gates XOR to the second count bit
  of n inputs. Measured: t >= 4 at n = 6 (round 851) and random solutions only from t = 9 (round 866). With W65full,
  a support class of the mixed-weight circuit that computes b2 on its own support of size s costs at least s^2 / c
  wires, which is the missing class step of route R1. Lean 4 core only, definitions only, no axioms.
-/
import lib.acc.AccW65Stmt
namespace LibAccW65Full
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)

/-- The first t gates read every one of the first n positions with a weight in {1, 2, 4, 5}. -/
def fullW (a : Nat → Nat → Nat) (t n : Nat) : Prop :=
  ∀ g e, g < t → e < n → a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5

/-- **W65full (open):** full-support gates computing the second count bit are at least linear in number. -/
def W65full : Prop := ∃ c : Nat, ∀ (n t : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat), fullW a t n →
  (∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) t y = b2f (cntB y n)) → n ≤ c * (t + 1)

end LibAccW65Full

#print axioms LibAccW65Full.fullW
#print axioms LibAccW65Full.W65full
