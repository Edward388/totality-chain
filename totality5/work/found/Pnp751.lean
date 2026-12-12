/-
  T330 piece 751. found/Pnp751 -- the size of the layered circuit (route (a)-3, step (a3-3): the
  register-program circuit has polynomial size).

  sizeC (Pnp679) adds over concatenation (sizeC_app); renaming variables keeps the gate count
  (gates_renF). With P = 3 * 2^(3k) bounding each local-rule formula plus its wire (Pnp314.size_LF),
  a row has size at most n P, a layer J k P, and T layers T (W + 1) k P (size_stack). An input
  grid whose formulas have no gates has size J k (size_grid0), so the circuit genC of Pnp715 with
  such an input layer has size at most (W + 1) k + T (W + 1) k P (size_gen).
    * PB; gates_renF, sizeC_app, one_wire, fw_le, size_row, size_layer, size_stack, size_gridR0, size_grid0, size_gen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp715

namespace Found.Pnp751

open Found.Pnp9 (pow2)
open Found.Pnp314 (FmV gatesV LF size_LF)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp685 (renF)
open Found.Pnp688 (fw rowC layerC)
open Found.Pnp694 (stackC)
open Found.Pnp697 (gridR gridC)
open Found.Pnp715 (genC)

def PB (k : Nat) : Nat := 3 * pow2 (k + (k + k))

theorem gates_renF {A B : Type} (g : A -> B) : forall F : FmV A, gatesV (renF g F) = gatesV F
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => gates_renF g f
  | .and f h => by
    show gatesV (renF g f) + gatesV (renF g h) + 1 = gatesV f + gatesV h + 1
    rw [gates_renF g f, gates_renF g h]
  | .or f h => by
    show gatesV (renF g f) + gatesV (renF g h) + 1 = gatesV f + gatesV h + 1
    rw [gates_renF g f, gates_renF g h]

theorem sizeC_app : forall (A B : Circ), sizeC (A ++ B) = sizeC A + sizeC B
  | [], B => (Nat.zero_add _).symm
  | g :: A, B => by
    show gatesV g + 1 + sizeC (A ++ B) = gatesV g + 1 + sizeC A + sizeC B
    rw [sizeC_app A B]
    exact (Nat.add_assoc _ _ _).symm

theorem one_wire (g : FmV (Sum Nat Nat)) : sizeC [g] = gatesV g + 1 := rfl

theorem fw_le (delta : List Bool -> Nat -> Bool) (k W o j b : Nat) : gatesV (fw delta k W o j b) + 1 <= PB k := by
  show gatesV (renF _ (LF delta k W j b)) + 1 <= PB k
  rw [gates_renF]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 2) _) (size_LF delta k W j b)

theorem size_row (delta : List Bool -> Nat -> Bool) (k W o j : Nat) : forall n, sizeC (rowC delta k W o j n) <= n * PB k
  | 0 => Nat.zero_le _
  | n + 1 => by
    show sizeC (rowC delta k W o j n ++ [fw delta k W o j n]) <= (n + 1) * PB k
    rw [sizeC_app, one_wire, Nat.succ_mul]
    exact Nat.add_le_add (size_row delta k W o j n) (fw_le delta k W o j n)

theorem size_layer (delta : List Bool -> Nat -> Bool) (k W o : Nat) : forall J, sizeC (layerC delta k W o J) <= J * (k * PB k)
  | 0 => Nat.zero_le _
  | J + 1 => by
    show sizeC (layerC delta k W o J ++ rowC delta k W o J k) <= (J + 1) * (k * PB k)
    rw [sizeC_app, Nat.succ_mul]
    exact Nat.add_le_add (size_layer delta k W o J) (size_row delta k W o J k)

theorem size_stack (delta : List Bool -> Nat -> Bool) (k W : Nat) : forall T o, sizeC (stackC delta k W o T) <= T * ((W + 1) * (k * PB k))
  | 0, _ => Nat.zero_le _
  | T + 1, o => by
    show sizeC (Found.Pnp688.layerC delta k W o (W + 1) ++ stackC delta k W (o + (W + 1) * k) T) <= (T + 1) * ((W + 1) * (k * PB k))
    rw [sizeC_app, Nat.succ_mul T ((W + 1) * (k * PB k)), Nat.add_comm (T * ((W + 1) * (k * PB k)))]
    exact Nat.add_le_add (size_layer delta k W o (W + 1)) (size_stack delta k W T _)

theorem size_gridR0 (f : Nat -> Nat -> FmV (Sum Nat Nat)) (hf : forall j b, gatesV (f j b) = 0) (j : Nat) :
    forall n, sizeC (gridR f j n) = n
  | 0 => rfl
  | n + 1 => by
    show sizeC (gridR f j n ++ [f j n]) = n + 1
    rw [sizeC_app, one_wire, hf j n, size_gridR0 f hf j n, Nat.zero_add]

theorem size_grid0 (f : Nat -> Nat -> FmV (Sum Nat Nat)) (hf : forall j b, gatesV (f j b) = 0) (k : Nat) :
    forall J, sizeC (gridC f k J) = J * k
  | 0 => (Nat.zero_mul k).symm
  | J + 1 => by
    show sizeC (gridC f k J ++ gridR f J k) = (J + 1) * k
    rw [sizeC_app, size_grid0 f hf k J, size_gridR0 f hf J k, Nat.succ_mul]

/-- The size of the layered circuit with a gate-free input layer. -/
theorem size_gen (f : Nat -> Nat -> FmV (Sum Nat Nat)) (hf : forall j b, gatesV (f j b) = 0)
    (delta : List Bool -> Nat -> Bool) (k W T : Nat) :
    sizeC (genC f delta k W T) <= (W + 1) * k + T * ((W + 1) * (k * PB k)) := by
  show sizeC (gridC f k (W + 1) ++ stackC delta k W 0 T) <= _
  rw [sizeC_app, size_grid0 f hf k (W + 1)]
  exact Nat.add_le_add_left (size_stack delta k W T 0) _

end Found.Pnp751

#print axioms Found.Pnp751.gates_renF
#print axioms Found.Pnp751.sizeC_app
#print axioms Found.Pnp751.one_wire
#print axioms Found.Pnp751.fw_le
#print axioms Found.Pnp751.size_row
#print axioms Found.Pnp751.size_layer
#print axioms Found.Pnp751.size_stack
#print axioms Found.Pnp751.size_gridR0
#print axioms Found.Pnp751.size_grid0
#print axioms Found.Pnp751.size_gen
