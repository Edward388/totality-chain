/-
  T330 piece 2324. found/Pnp2324 -- the events of one register tagged with level and step (cell 3, local check of a
  run record).

  For one register the annotated operation list (Pnp2303 ann: each operation with the height before it) gives at
  most one event per step: a push of b at height h is a write W b on level h, a pop that returns b at height h + 1
  is a read R b on level h (evI). Selecting the events of one level in order (selL) is exactly the level list of
  Pnp2305 (lev_sel), so the grouping by level that the record check needs is a selection from one list whose items
  carry (level, step). Sorting that list by the key (level, step) groups it by level in step order.
    * evI, selL, lev_sel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2305

namespace Found.Pnp2324

set_option autoImplicit false

open Found.Pnp2303 (Op)
open Found.Pnp2305 (Ev lev)

/-- Events of an annotated operation list, tagged with (level, step). -/
def evI : Nat -> List (Op × Nat) -> List ((Nat × Nat) × Ev)
  | _, [] => []
  | s, (.psh b, h) :: A => ((h, s), .W b) :: evI (s + 1) A
  | s, (.pp (some b), h + 1) :: A => ((h, s), .R b) :: evI (s + 1) A
  | s, (.pp (some _), 0) :: A => evI (s + 1) A
  | s, (.pp none, _) :: A => evI (s + 1) A
  | s, (.sk, _) :: A => evI (s + 1) A

/-- The events of level l, in order. -/
def selL (l : Nat) : List ((Nat × Nat) × Ev) -> List Ev
  | [] => []
  | ((k, _), e) :: A => match Nat.beq k l with
    | true => e :: selL l A
    | false => selL l A

theorem lev_sel (l : Nat) : forall (A : List (Op × Nat)) (s : Nat), lev l A = selL l (evI s A)
  | [], _ => rfl
  | (.psh b, h) :: A, s => by
    show (match Nat.beq h l with | true => Ev.W b :: lev l A | false => lev l A) =
      (match Nat.beq h l with | true => Ev.W b :: selL l (evI (s + 1) A) | false => selL l (evI (s + 1) A))
    rw [lev_sel l A (s + 1)]
  | (.pp (some b), h + 1) :: A, s => by
    show (match Nat.beq (h + 1) (l + 1) with | true => Ev.R b :: lev l A | false => lev l A) =
      (match Nat.beq h l with | true => Ev.R b :: selL l (evI (s + 1) A) | false => selL l (evI (s + 1) A))
    rw [lev_sel l A (s + 1)]
    rfl
  | (.pp (some b), 0) :: A, s => by
    show (match Nat.beq 0 (l + 1) with | true => Ev.R b :: lev l A | false => lev l A) = selL l (evI (s + 1) A)
    rw [lev_sel l A (s + 1)]
    rfl
  | (.pp none, _) :: A, s => lev_sel l A (s + 1)
  | (.sk, _) :: A, s => lev_sel l A (s + 1)

end Found.Pnp2324
#print axioms Found.Pnp2324.evI
#print axioms Found.Pnp2324.selL
#print axioms Found.Pnp2324.lev_sel
