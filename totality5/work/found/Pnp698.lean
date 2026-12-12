/-
  T330 piece 698. found/Pnp698 -- the window a block reads is cut out of its predecessor's window
  (route (a)-2, step (iv): the local check of the PPST alternating simulation).

  Stacks are lists with the top first and top b u is the first b bits (Pnp671). If the stack v at the
  start of block j is a suffix u = D ++ v of the stack u after its predecessor (Pnp696), then the top
  d + b bits of u, d = |D|, are D followed by the top b bits of v (top_app), so dropping d bits from
  them gives the window of block j (window_pred). The predecessor went lower than h + b and a block
  moves at most b, so d < 2b: a checker that keeps the top 3b bits of every block's output and the
  stack heights can recompute every block's input window from one earlier output window per stack.
    * dropF; e1, top_app, drop_app, window_pred, window_init.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp696

namespace Found.Pnp698

open Found.Pnp671 (top)

theorem e1 (a b : Nat) : a + 1 + b = a + b + 1 := by
  rw [Nat.add_assoc, Nat.add_comm 1 b, <- Nat.add_assoc]

/-- Drop the first n bits. -/
def dropF : Nat -> List Bool -> List Bool
  | 0, u => u
  | _ + 1, [] => []
  | n + 1, _ :: u => dropF n u

theorem top_app (b : Nat) (v : List Bool) : forall D : List Bool, top (D.length + b) (D ++ v) = D ++ top b v
  | [] => by
    show top (0 + b) v = top b v
    rw [Nat.zero_add]
  | x :: D => by
    show top (D.length + 1 + b) (x :: (D ++ v)) = x :: (D ++ top b v)
    rw [e1]
    exact congrArg (List.cons x) (top_app b v D)

theorem drop_app (w : List Bool) : forall D : List Bool, dropF D.length (D ++ w) = w
  | [] => rfl
  | _ :: D => drop_app w D

/-- The window of block j is the predecessor's window of d + b bits without its first d bits. -/
theorem window_pred (b : Nat) (u v D : List Bool) (h : u = D ++ v) :
    top b v = dropF D.length (top (D.length + b) u) := by
  rw [h, top_app, drop_app]

/-- With no predecessor the window is read off the initial stack the same way. -/
theorem window_init (b : Nat) (c0 v D : List Bool) (h : c0 = D ++ v) :
    top b v = dropF D.length (top (D.length + b) c0) :=
  window_pred b c0 v D h

end Found.Pnp698

#print axioms Found.Pnp698.e1
#print axioms Found.Pnp698.top_app
#print axioms Found.Pnp698.drop_app
#print axioms Found.Pnp698.window_pred
#print axioms Found.Pnp698.window_init
