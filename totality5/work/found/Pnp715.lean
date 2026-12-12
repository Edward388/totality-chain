/-
  T330 piece 715. found/Pnp715 -- the circuit of T steps of a multi-track Turing machine (route (a)-3,
  step (a3-2): the machine that runs register programs, Pnp56, as a circuit).

  genC f delta k W T is an input layer of cell formulas f j b (j <= W, b < k) followed by T layers of
  the local rule delta (Pnp694). If the f j b read only the input bits, wire T * M' + j * k + b
  (M' = (W + 1) * k) holds the T-step run of the local machine from the evaluated input layer
  (gen_circuit). For a multi-track machine M (Pnp43) with the rule Pnp43.rule M and k = K M, an input
  layer whose value is the layout of a configuration c that stays inside for T steps gives, on the
  last layer, the layout of c after T steps (tmk_circuit, from Pnp314.circuit_ok and
  Pnp44.simulate).
    * genC; gen_len, gen_circuit, tmk_circuit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp700
import found.Pnp44

namespace Found.Pnp715

open Found.Pnp10 (Conf)
open Found.Pnp314 (FmV evV runL circuit_ok)
open Found.Pnp679 (Circ rdW rdV accC evalC len_accC evalC_app)
open Found.Pnp682 (ReadsLt)
open Found.Pnp694 (stackC stack_eval)
open Found.Pnp697 (gridC len_grid grid_eval)
open Found.Pnp43 (TMk K rule)
open Found.Pnp44 (TCk tmRun lay Inside simulate)

/-- Input layer of cell formulas, then T layers. -/
def genC (f : Nat -> Nat -> FmV (Sum Nat Nat)) (delta : List Bool -> Nat -> Bool) (k W T : Nat) : Circ :=
  gridC f k (W + 1) ++ stackC delta k W 0 T

theorem gen_len (f : Nat -> Nat -> FmV (Sum Nat Nat)) (k W : Nat) (x : Nat -> Bool) :
    (evalC x (gridC f k (W + 1))).length = 0 + (W + 1) * k := by
  show (accC x [] (gridC f k (W + 1))).length = 0 + (W + 1) * k
  rw [len_accC, len_grid]
  rfl

/-- The circuit computes the T-step run of the local machine from the evaluated input layer. -/
theorem gen_circuit (f : Nat -> Nat -> FmV (Sum Nat Nat)) (delta : List Bool -> Nat -> Bool) (k W T : Nat)
    (hf : forall j b, ReadsLt 0 (f j b)) (x : Nat -> Bool) (j b : Nat) (hj : j <= W) (hb : b < k) :
    rdW (evalC x (genC f delta k W T)) (0 + T * ((W + 1) * k) + j * k + b) =
      runL delta k W T (fun j' b' => evV (rdV x []) (f j' b')) j b := by
  show rdW (evalC x (gridC f k (W + 1) ++ stackC delta k W 0 T)) _ = _
  rw [evalC_app]
  refine stack_eval delta k W x T 0 _ _ (gen_len f k W x) (fun j' b' hj' hb' => ?_) j b hj hb
  have q := grid_eval f k (W + 1) x [] (fun j2 b2 _ _ => hf j2 b2) j' b' (Nat.lt_succ_of_le hj') hb'
  have e : (0 : Nat) + j' * k + b' = ([] : List Bool).length + (j' * k + b') := Nat.add_assoc 0 (j' * k) b'
  rw [e]
  exact q

/-- The circuit of a multi-track machine computes the layout after T steps. -/
theorem tmk_circuit (M : TMk) (W T : Nat) (f : Nat -> Nat -> FmV (Sum Nat Nat)) (hf : forall j b, ReadsLt 0 (f j b))
    (x : Nat -> Bool) (c : TCk) (hfc : forall j b, evV (rdV x []) (f j b) = lay M c j b)
    (hin : Inside M W T c) (htW : forall i, i < M.k + 1 -> c.tape W i = false)
    (hq : c.q.length = M.m) (hnext : forall a s, (M.next a s).length = M.m) (j b : Nat) (hj : j <= W) (hb : b < K M) :
    rdW (evalC x (genC f (rule M) (K M) W T)) (0 + T * ((W + 1) * K M) + j * K M + b) = lay M (tmRun M T c) j b := by
  rw [gen_circuit f (rule M) (K M) W T hf x j b hj hb, circuit_ok]
  rw [<- simulate M W T c hin htW hq hnext T (Nat.lt_succ_self T) j (Nat.lt_succ_of_le hj) b hb]
  exact Found.Pnp44.runW_ext M W _ _ (fun j' _ b' _ => hfc j' b') T j (Nat.lt_succ_of_le hj) b hb

end Found.Pnp715

#print axioms Found.Pnp715.gen_len
#print axioms Found.Pnp715.gen_circuit
#print axioms Found.Pnp715.tmk_circuit
