/-
  lib/acc/AccW67Stmt.lean — T46 shared library, P vs NP cell 5' (round 1330). **Open statement for wall W67 (not a
  proof).** wiresL G n counts the wires of a list of MOD_6 gates on the inputs below n. W67 says: depth-2 circuits of
  MOD_6 gates whose top reads the number of gates on mod 6 and computes the second count bit need n^a <= C (W + 1)^b
  wires for fixed a > b (a superlinear wire bound). AccW66Quad gives it only with few large gates. Lean 4 core only,
  definitions only, no axioms.
-/
import lib.acc.AccW66Quad
namespace LibAccW67Stmt
set_option autoImplicit false
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccIndepGreedy (cnt rd)
open LibAccUnitPick (ups)

/-- Wires of the gates G on the inputs below n. -/
def wiresL : List (List Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (ws, _) :: G, n => cnt (rd ws) (ups n) + wiresL G n

/-- **W67 (open):** a superlinear wire bound for the second count bit with a top reading the number of gates on. -/
def W67 : Prop := ∃ C a b : Nat, b < a ∧ ∀ (n : Nat) (G : List (List Nat × Nat)) (psi : Nat → Bool),
  (∀ x : List Bool, x.length = n → psi (md 6 (cntGW G x)) = b2t (cntB x)) → n ^ a ≤ C * (wiresL G n + 1) ^ b

end LibAccW67Stmt

#print axioms LibAccW67Stmt.wiresL
#print axioms LibAccW67Stmt.W67
