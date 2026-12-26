/-
  lib/acc/AccW65Stmt.lean — T46 shared library, P vs NP cell 5' (round 864). **Open statements for wall W65 (not
  proofs).** Precise Lean statements of what is still open for mixed-weight depth-2 MOD_6 circuits, as Prop
  definitions only: wiresM counts nonzero weights; W65 says every XOR-of-MOD_6 circuit with weights in {0, 1, 2, 4, 5}
  computing the second count bit of n inputs has n^2 <= C (n + wires) for one constant C; W65pand says the same for
  the AND of the two half parities with h (n - h) on the left (if it fails, b2 = b2(x) xor b2(y) xor
  AND recursion may give O(n log n) circuits); W65nlogn states that opposite direction. Lean 4 core only, definitions only, no axioms.
-/
import lib.acc.AccWires2Q
namespace LibAccW65Stmt
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccPandCoef (pandF)

/-- Wires of a weighted circuit: nonzero weights a g e with g < r, e < n. -/
def wiresM (a : Nat → Nat → Nat) (r n : Nat) : Nat :=
  gsum (fun g => gsum (fun e => ind (!Nat.beq (a g e) 0)) n) r

/-- Weights in {0, 1, 2, 4, 5}. -/
def mixW (a : Nat → Nat → Nat) : Prop := ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5

/-- **W65 (open):** quadratic wires for the second count bit, mixed weights. -/
def W65 : Prop := ∃ C : Nat, ∀ (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat), mixW a →
  (∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n)) →
  n * n ≤ C * (n + wiresM a r n)

/-- **W65pand (open):** quadratic wires for the AND of the two half parities, mixed weights. -/
def W65pand : Prop := ∃ C : Nat, ∀ (n hh r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat), mixW a → hh ≤ n →
  (∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = pandF n hh y) →
  hh * (n - hh) ≤ C * (n + wiresM a r n)

/-- **W65nlogn (open, the opposite direction):** an O(n log n)-wire mixed-weight circuit family for the second count
    bit; W65 and W65nlogn cannot both hold. -/
def W65nlogn : Prop := ∃ C : Nat, ∀ k : Nat, ∃ (r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat), mixW a ∧
  (∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y (2 ^ k)))) r y = b2f (cntB y (2 ^ k))) ∧
  wiresM a r (2 ^ k) ≤ C * (k + 1) * 2 ^ k

end LibAccW65Stmt

#print axioms LibAccW65Stmt.wiresM
#print axioms LibAccW65Stmt.mixW
#print axioms LibAccW65Stmt.W65
#print axioms LibAccW65Stmt.W65pand
#print axioms LibAccW65Stmt.W65nlogn
