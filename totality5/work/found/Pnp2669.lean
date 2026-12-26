/-
  T330 piece 2669. found/Pnp2669 -- W53s attack (s2), step s2c: the exact wall on the cell of the all-ones input.
  For a depth-2 circuit with period-6 gates and top MOD_6 accepting {0} that computes AND, take the residues
  rb1 g = (linear form of g at the all-ones input) mod 3. The cell Cell1 of all inputs with the same residues contains
  the all-ones input (cell_one), and on Cell1 the circuit with the reduced period-2 gates (Pnp2666.redG) still computes
  AND (and_cell). So the remaining case of W53s is exactly: a period-2 circuit of the same size that equals AND on Cell1
  (W53Cell). Pnp2659.w53r_and settles this when Cell1 holds a sub-cube of dimension B (after the block substitution);
  the open part is a small Cell1.
    * Cell1, cell_one, and_cell, W53Cell, w53_to_cell.
  CIC dependence: none.
-/
import found.Pnp2668
namespace Found.Pnp2669
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)

/-- The residue of each gate's linear form at the all-ones input. -/
def rb1 (n : Nat) (g : Gate) : Nat := md 3 (lsum g.1 (fun _ => true) n)

/-- The cell of the all-ones input. -/
def Cell1 (n : Nat) (gs : List Gate) (x : Nat -> Bool) : Prop :=
  forall g, List.Mem g gs -> md 3 (lsum g.1 x n) = rb1 n g

theorem cell_one (n : Nat) (gs : List Gate) : Cell1 n gs (fun _ => true) := fun _ _ => rfl

/-- **On the cell of the all-ones input the reduced circuit computes AND.** -/
theorem and_cell (n c : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt n x gs)) 0 = LibAccDagAnd.andB x n)
    (x : Nat -> Bool) (hx : Cell1 n gs x) :
    Nat.beq (md 6 (c + Found.Pnp2589.cnt n x (Found.Pnp2666.redG (rb1 n) gs))) 0 = LibAccDagAnd.andB x n := by
  rw [Found.Pnp2666.cnt_red n x (rb1 n) gs (fun g hg => ⟨hp g hg, hx g hg⟩)]
  exact hC x

/-- The cell form of the remaining W53s case: period-2 gates computing AND on the cell. -/
def W53Cell (n c : Nat) (gs : List Gate) : Prop :=
  (forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v) /\
  forall x, Cell1 n gs x -> Nat.beq (md 6 (c + Found.Pnp2589.cnt n x (Found.Pnp2666.redG (rb1 n) gs))) 0 = LibAccDagAnd.andB x n

/-- **Every period-6 AND circuit gives the cell case with the same number of gates.** -/
theorem w53_to_cell (n c : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt n x gs)) 0 = LibAccDagAnd.andB x n) :
    (forall g, List.Mem g (Found.Pnp2666.redG (rb1 n) gs) -> forall v, g.2 (v + 2) = g.2 v) /\
    (Found.Pnp2666.redG (rb1 n) gs).length = gs.length /\
    forall x, Cell1 n gs x -> Nat.beq (md 6 (c + Found.Pnp2589.cnt n x (Found.Pnp2666.redG (rb1 n) gs))) 0 = LibAccDagAnd.andB x n :=
  ⟨Found.Pnp2666.redG_per (rb1 n) gs, Found.Pnp2666.len_redG (rb1 n) gs, and_cell n c gs hp hC⟩

end Found.Pnp2669

#print axioms Found.Pnp2669.cell_one
#print axioms Found.Pnp2669.and_cell
#print axioms Found.Pnp2669.w53_to_cell
