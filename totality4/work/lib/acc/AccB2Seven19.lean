/-
  lib/acc/AccB2Seven19.lean — T46 shared library, P vs NP cell 5' (round 1517). An explicit depth-2 MOD_6 circuit on 7
  inputs with 19 wires that computes the second count bit b2(x) = [|x| mod 4 >= 2], in the gate model of AccB2Six11
  (each gate is on when (sum of w_i x_i + c) mod 6 is nonzero; the top reads the number of gates on, mod 6, through a
  table). Gates: the big gate (2, 3, 3, 3, 3, 3, 3) with constant 3 (7 wires), a repair gate (0, 1, 3, 3, 3, 3, 4) with
  constant 1 (6 wires), and one single-input gate for each of x_1 .. x_6 (6 wires); top table psi7 = 1 exactly on
  1, 3, 4 (mod 6). The repair gate separates the counts 0 and 6 of x_1 .. x_6 that the 6-input circuit cannot
  (round 1512). Checked on all 128 inputs by evaluation (seven_ok), with seven_wires = 19 and seven_gates = 8.
  Found by a search over one extra gate added to the 6-input circuit (round 1517, scratchpad c7x.py).
    psi7, circ7, seven_ok, seven_wires, seven_gates
  Lean 4 core only, proofs by evaluation, no axioms.
-/
import lib.acc.AccB2Six11
namespace LibAccB2Seven19
set_option autoImplicit false
open LibAccB2Six11 (onCount b2 allIn wires)

/-- the top table: 1 exactly when the number of gates on is 1, 3 or 4 mod 6 -/
def psi7 (k : Nat) : Bool := Nat.beq (k % 6) 1 || Nat.beq (k % 6) 3 || Nat.beq (k % 6) 4

/-- the 7-input circuit -/
def circ7 : List (List Nat × Nat) :=
  [([2,3,3,3,3,3,3], 3), ([0,1,3,3,3,3,4], 1),
   ([0,1,0,0,0,0,0], 0), ([0,0,1,0,0,0,0], 0), ([0,0,0,1,0,0,0], 0),
   ([0,0,0,0,1,0,0], 0), ([0,0,0,0,0,1,0], 0), ([0,0,0,0,0,0,1], 0)]

set_option maxRecDepth 20000 in
/-- the circuit computes b2 on every 0/1 input of length 7 -/
theorem seven_ok : (allIn 7).all (fun x => Bool.beq (psi7 (onCount x circ7)) (b2 x)) = true := rfl

/-- it has 19 wires -/
theorem seven_wires : wires circ7 = 19 := rfl

/-- it has 8 gates, all with 7 weights -/
theorem seven_gates : circ7.length = 8 ∧ circ7.all (fun g => Nat.beq g.1.length 7) = true := ⟨rfl, rfl⟩

end LibAccB2Seven19
#print axioms LibAccB2Seven19.seven_ok
#print axioms LibAccB2Seven19.seven_wires
#print axioms LibAccB2Seven19.seven_gates
