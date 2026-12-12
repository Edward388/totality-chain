/-
  T330 piece 694. found/Pnp694 -- T stacked layers of the circuit compute T steps of the layered
  machine (route (a)-3, step (a3-1): the circuit of a time-T computation).

  stackC o T puts T copies of layerC (Pnp688) after each other, layer t reading the wires
  o + t * M + j * k + b with M = (W + 1) * k. If the input wires hold the configuration C, then after
  running stackC the wires o + T * M + j * k + b hold runL T C (Pnp314), the T-step run of the local
  machine (stack_eval), and there are o + (T + 1) * M wires in all (len_stack). So a machine of time
  T and width W has a circuit of size T * (W + 1) * k times the size of one cell formula.
    * stackC; runL_comm, off_eq, len_stack, stack_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp691
import lib.Semi

namespace Found.Pnp694

open Found.Pnp10 (Conf)
open Found.Pnp314 (layer runL)
open Found.Pnp679 (Circ rdW accC len_accC accC_app)
open Found.Pnp688 (layerC len_layer)
open Found.Pnp691 (layer_eval)

/-- T layers, the first reading the wires from offset o. -/
def stackC (delta : List Bool -> Nat -> Bool) (k W : Nat) : Nat -> Nat -> Circ
  | _, 0 => []
  | o, T + 1 => layerC delta k W o (W + 1) ++ stackC delta k W (o + (W + 1) * k) T

theorem runL_comm (delta : List Bool -> Nat -> Bool) (k W : Nat) : forall (t : Nat) (C : Conf),
    runL delta k W t (layer delta k W C) = layer delta k W (runL delta k W t C)
  | 0, _ => rfl
  | t + 1, C => congrArg (layer delta k W) (runL_comm delta k W t C)

theorem off_eq (o M T : Nat) : o + M + T * M = o + (T + 1) * M := by lib_nat

theorem len_stack (delta : List Bool -> Nat -> Bool) (k W : Nat) (x : Nat -> Bool) :
    forall (T o : Nat) (vs : List Bool), vs.length = o + (W + 1) * k ->
      (accC x vs (stackC delta k W o T)).length = o + (T + 1) * ((W + 1) * k)
  | 0, o, vs, hv => by
    show vs.length = o + (0 + 1) * ((W + 1) * k)
    rw [hv, Nat.zero_add, Nat.one_mul]
  | T + 1, o, vs, hv => by
    show (accC x vs (layerC delta k W o (W + 1) ++ stackC delta k W (o + (W + 1) * k) T)).length = _
    rw [accC_app]
    have h1 : (accC x vs (layerC delta k W o (W + 1))).length = o + (W + 1) * k + (W + 1) * k := by
      rw [len_accC, len_layer, hv]
    rw [len_stack delta k W x T (o + (W + 1) * k) _ h1, off_eq o ((W + 1) * k) (T + 1)]

/-- After T layers the last wires hold the T-step run. -/
theorem stack_eval (delta : List Bool -> Nat -> Bool) (k W : Nat) (x : Nat -> Bool) :
    forall (T o : Nat) (vs : List Bool) (C : Conf), vs.length = o + (W + 1) * k ->
      (forall j b, j <= W -> b < k -> rdW vs (o + j * k + b) = C j b) ->
      forall j b, j <= W -> b < k ->
        rdW (accC x vs (stackC delta k W o T)) (o + T * ((W + 1) * k) + j * k + b) = runL delta k W T C j b
  | 0, o, vs, C, _, hC, j, b, hj, hb => by
    rw [Nat.zero_mul, Nat.add_zero]; exact hC j b hj hb
  | T + 1, o, vs, C, hv, hC, j, b, hj, hb => by
    show rdW (accC x vs (layerC delta k W o (W + 1) ++ stackC delta k W (o + (W + 1) * k) T))
      (o + (T + 1) * ((W + 1) * k) + j * k + b) = layer delta k W (runL delta k W T C) j b
    rw [accC_app, <- off_eq o ((W + 1) * k) T, <- runL_comm]
    have h1 : (accC x vs (layerC delta k W o (W + 1))).length = o + (W + 1) * k + (W + 1) * k := by
      rw [len_accC, len_layer, hv]
    have h2 : forall j' b', j' <= W -> b' < k ->
        rdW (accC x vs (layerC delta k W o (W + 1))) (o + (W + 1) * k + j' * k + b') = layer delta k W C j' b' :=
      fun j' b' hj' hb' => by
        rw [<- hv, Nat.add_assoc]
        exact layer_eval delta k W o x vs C hv hC j' b' hj' hb'
    exact stack_eval delta k W x T (o + (W + 1) * k) _ (layer delta k W C) h1 h2 j b hj hb

end Found.Pnp694

#print axioms Found.Pnp694.runL_comm
#print axioms Found.Pnp694.off_eq
#print axioms Found.Pnp694.len_stack
#print axioms Found.Pnp694.stack_eval
