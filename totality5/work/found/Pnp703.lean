/-
  T330 piece 703. found/Pnp703 -- the circuit of T steps of a Turing machine (route (a)-3, step
  (a3-1) closed: a Turing machine run as a circuit of T + 1 layers).

  Start the Turing machine M with the tape given by formulas tF on the input bits x, the head at
  pos0 and the state q0. If the head stays inside the width W for T steps (Pnp13.Inside), the tape
  cell W is blank and the state has M.m bits, then the wire T * M' + j * k + b of the circuit tmC
  (Pnp700; k = M.m + 2 bits per cell, M' = (W + 1) * k) holds bit b of cell j of the layout of the
  machine after T steps (tm_run_circuit): circuit_ok (Pnp314) turns the layered run into the run of
  the width-W machine and simulate (Pnp13) turns that into the Turing machine. The circuit has
  (T + 1) (W + 1) (M.m + 2) wires, each a formula of constant size (Pnp314.size_LF).
    * tm_run_circuit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp700

namespace Found.Pnp703

open Found.Pnp12 (TM rule encC)
open Found.Pnp13 (TC tmRun lay Inside simulate)
open Found.Pnp314 (FmV evV runL circuit_ok)
open Found.Pnp679 (rdW rdV evalC)
open Found.Pnp682 (ReadsLt)
open Found.Pnp700 (tmC tm_circuit)

/-- The circuit computes the layout of the Turing machine after T steps. -/
theorem tm_run_circuit (M : TM) (W T : Nat) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat) (q0 : List Bool)
    (ht : forall j, ReadsLt 0 (tF j)) (x : Nat -> Bool)
    (hin : Inside M W T (TC.mk (fun i => evV (rdV x []) (tF i)) pos0 q0))
    (htW : evV (rdV x []) (tF W) = false) (hq : q0.length = M.m)
    (hnext : forall a s, (M.next a s).length = M.m) (j b : Nat) (hj : j <= W) (hb : b < M.m + 2) :
    rdW (evalC x (tmC (rule M) (M.m + 2) W T tF pos0 q0)) (0 + T * ((W + 1) * (M.m + 2)) + j * (M.m + 2) + b) =
      lay (tmRun M T (TC.mk (fun i => evV (rdV x []) (tF i)) pos0 q0)) j b := by
  rw [tm_circuit (rule M) (M.m + 2) W T tF pos0 q0 ht x j b hj hb, circuit_ok]
  exact simulate M W T (TC.mk (fun i => evV (rdV x []) (tF i)) pos0 q0) hin htW hq hnext T (Nat.lt_succ_self T)
    j (Nat.lt_succ_of_le hj) b

end Found.Pnp703

#print axioms Found.Pnp703.tm_run_circuit
