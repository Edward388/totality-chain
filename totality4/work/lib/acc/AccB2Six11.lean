/-
  lib/acc/AccB2Six11.lean — T46 shared library, P vs NP cell 5' (round 1510). An explicit depth-2 MOD_6 circuit on 6
  inputs with 11 wires that computes the second count bit b2(x) = [|x| mod 4 >= 2]: each gate is on when
  (sum of w_i x_i + c) mod 6 is nonzero, and the top reads the number of gates that are on, mod 6, through the table
  psi = (0, 0, 1, 0, 1, 1). Found by the Kamiak SAT search of round 1504 (job 32282225) and checked here on all 64
  inputs by evaluation (six_ok), with the wire count (six_wires = 11). So the fewest wires for b2 on 6 inputs is at
  most 11; the searches of rounds 1361 and 1504-1509 give at least 9.
    dot, gateOn, onCount, psi, b2, allIn, wires, circ, six_ok, six_wires, six_gates
  Lean 4 core only, proofs by evaluation, no axioms.
-/
namespace LibAccB2Six11
set_option autoImplicit false

/-- weighted sum of the inputs -/
def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, x :: xs => w * x + dot ws xs

/-- a MOD_6 gate (weights, constant) is on when the weighted sum plus the constant is not 0 mod 6 -/
def gateOn (x : List Nat) (g : List Nat × Nat) : Bool :=
  !(Nat.beq ((dot g.1 x + g.2) % 6) 0)

/-- number of gates that are on -/
def onCount (x : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | g :: gs => cond (gateOn x g) 1 0 + onCount x gs

/-- the top gate's table on the count of on gates mod 6 -/
def psi (k : Nat) : Bool := Nat.beq (k % 6) 2 || Nat.beq (k % 6) 4 || Nat.beq (k % 6) 5

/-- the second count bit -/
def b2 (x : List Nat) : Bool := Nat.ble 2 ((x.foldr (· + ·) 0) % 4)

/-- all 0/1 inputs of length n -/
def allIn : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allIn n).map (fun x => 0 :: x) ++ (allIn n).map (fun x => 1 :: x)

/-- wires: the nonzero weights (mod 6) of all gates -/
def wires : List (List Nat × Nat) → Nat
  | [] => 0
  | g :: gs => (g.1.filter (fun a => !(Nat.beq (a % 6) 0))).length + wires gs

/-- the circuit found in round 1504 -/
def circ : List (List Nat × Nat) :=
  [([2,3,3,3,3,3], 3), ([0,0,0,0,0,0], 0), ([0,0,0,0,1,0], 0), ([0,0,0,0,0,0], 4), ([0,0,0,0,0,0], 0),
   ([0,0,0,0,0,0], 4), ([0,0,0,0,0,0], 0), ([0,0,0,0,0,5], 0), ([0,0,0,1,0,0], 0), ([0,0,5,0,0,0], 0),
   ([0,4,0,0,0,0], 0)]

/-- the circuit computes b2 on every 0/1 input of length 6 -/
theorem six_ok : (allIn 6).all (fun x => Bool.beq (psi (onCount x circ)) (b2 x)) = true := rfl

/-- it has 11 wires -/
theorem six_wires : wires circ = 11 := rfl

/-- it has 11 gates, all with 6 weights -/
theorem six_gates : circ.length = 11 ∧ circ.all (fun g => Nat.beq g.1.length 6) = true := ⟨rfl, rfl⟩

end LibAccB2Six11
#print axioms LibAccB2Six11.six_ok
#print axioms LibAccB2Six11.six_wires
#print axioms LibAccB2Six11.six_gates
