/-
  lib/acc/AccW65Win.lean — T46 shared library, P vs NP cell 5' (round 887). **Open statement W65win (not a proof):
  the pair-winning step for mixed weights.** fanin a g n = number of inputs below n with nonzero weight in gate g.
  W65win: there is C such that for every XOR-of-MOD_6 circuit with weights in {0, 1, 2, 4, 5} computing the second
  count bit, the pairs i < j < n can be assigned to gates reading both, each gate g receiving at most C * fanin pairs.
  This is the 0/1 step AccGateWin.gate_win (pairs won <= 22 per wire, AccWires2) with mixed weights; it gives W65
  (n (n - 1) / 2 <= C * wires). The 0/1 proof uses that a gate is a function of |x and S|; with mixed weights a gate
  is not symmetric on its support, which is where it breaks (round 887). Lean 4 core only, definitions only, no axioms.
-/
import lib.acc.AccFE7
namespace LibAccW65Win
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)

/-- Number of inputs below n read by gate g. -/
def fanin (a : Nat → Nat → Nat) (g n : Nat) : Nat := gsum (fun e => ind (!Nat.beq (a g e) 0)) n

/-- Number of pairs i < j < n assigned to gate g by the assignment asg. -/
def won (asg : Nat → Nat → Nat) (g n : Nat) : Nat :=
  gsum (fun j => gsum (fun i => ind (Nat.beq (asg i j) g)) j) n

/-- **W65win (open).** -/
def W65win : Prop := ∃ C : Nat, ∀ (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat), LibAccW65Stmt.mixW a →
  (∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n)) →
  ∃ asg : Nat → Nat → Nat, (∀ i j, i < j → j < n → asg i j < r ∧ a (asg i j) i ≠ 0 ∧ a (asg i j) j ≠ 0) ∧
    ∀ g, g < r → won asg g n ≤ C * fanin a g n

end LibAccW65Win

#print axioms LibAccW65Win.fanin
#print axioms LibAccW65Win.won
#print axioms LibAccW65Win.W65win
