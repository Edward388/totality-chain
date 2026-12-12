/-
  T330 piece 700. found/Pnp700 -- the circuit of a T-step local machine run from an input layer
  (route (a)-3, step (a3-1): input layer and T layers together).

  The circuit tmC puts the input layer gridC (cellF tF pos0 q0) (Pnp697) before T layers stackC
  (Pnp694). If the tape formulas read only input bits, then on input x its wire T * M + j * k + b,
  M = (W + 1) * k, holds bit b of cell j after T steps of the local machine started from the layout
  encC of the tape x evaluated by tF (tm_circuit). Together with Pnp13.simulate this is the circuit of
  T steps of a Turing machine.
    * tmC; init_len, init_val, tm_circuit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp697
import found.Pnp694

namespace Found.Pnp700

open Found.Pnp10 (Conf)
open Found.Pnp12 (encC)
open Found.Pnp314 (FmV evV runL)
open Found.Pnp679 (Circ rdW rdV accC evalC len_accC evalC_app)
open Found.Pnp682 (ReadsLt)
open Found.Pnp694 (stackC stack_eval)
open Found.Pnp697 (gridC cellF len_grid grid_eval cellF_val reads_cellF)

/-- Input layer, then T layers. -/
def tmC (delta : List Bool -> Nat -> Bool) (k W T : Nat) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat)
    (q0 : List Bool) : Circ :=
  gridC (cellF tF pos0 q0) k (W + 1) ++ stackC delta k W 0 T

theorem init_len (k W : Nat) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat) (q0 : List Bool) (x : Nat -> Bool) :
    (evalC x (gridC (cellF tF pos0 q0) k (W + 1))).length = 0 + (W + 1) * k := by
  show (accC x [] (gridC (cellF tF pos0 q0) k (W + 1))).length = 0 + (W + 1) * k
  rw [len_accC, len_grid]
  rfl

theorem init_val (k W : Nat) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat) (q0 : List Bool) (x : Nat -> Bool)
    (ht : forall j, ReadsLt 0 (tF j)) (j b : Nat) (hj : j <= W) (hb : b < k) :
    rdW (evalC x (gridC (cellF tF pos0 q0) k (W + 1))) (0 + j * k + b) =
      encC (fun i => evV (rdV x []) (tF i)) pos0 q0 j b := by
  have q := grid_eval (cellF tF pos0 q0) k (W + 1) x [] (fun j' b' _ _ => reads_cellF 0 tF pos0 q0 j' (ht j') b')
    j b (Nat.lt_succ_of_le hj) hb
  have e : (0 : Nat) + j * k + b = ([] : List Bool).length + (j * k + b) := Nat.add_assoc 0 (j * k) b
  rw [e]
  exact q.trans (cellF_val (rdV x []) tF pos0 q0 j b)

/-- The circuit computes the T-step run of the local machine from the encoded input. -/
theorem tm_circuit (delta : List Bool -> Nat -> Bool) (k W T : Nat) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat)
    (q0 : List Bool) (ht : forall j, ReadsLt 0 (tF j)) (x : Nat -> Bool) (j b : Nat) (hj : j <= W) (hb : b < k) :
    rdW (evalC x (tmC delta k W T tF pos0 q0)) (0 + T * ((W + 1) * k) + j * k + b) =
      runL delta k W T (encC (fun i => evV (rdV x []) (tF i)) pos0 q0) j b := by
  show rdW (evalC x (gridC (cellF tF pos0 q0) k (W + 1) ++ stackC delta k W 0 T)) _ = _
  rw [evalC_app]
  exact stack_eval delta k W x T 0 _ _ (init_len k W tF pos0 q0 x)
    (fun j' b' hj' hb' => init_val k W tF pos0 q0 x ht j' b' hj' hb') j b hj hb

end Found.Pnp700

#print axioms Found.Pnp700.init_len
#print axioms Found.Pnp700.init_val
#print axioms Found.Pnp700.tm_circuit
