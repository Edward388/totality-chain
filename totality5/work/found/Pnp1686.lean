/-
  T330 piece 1686. found/Pnp1686 -- the upper cells of the honest readout (route (a)-2, PNP_MAP note 91
  progress 335, completeness step H6q-2a): after a block the true register is the window result u put
  on the part below the window s (block_runS, Pnp1240). Cells counted from the bottom: cell |s| + e of
  u ++ s is cell e of u (cell_hi, through nth_app_r). So the second hypothesis of okCP_cells (Pnp1685)
  holds whenever lo' + n = |s| (h2_of).

  nth_app_r, cell_hi, h2_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp672

namespace Found.Pnp1686

set_option autoImplicit false

open Found.Pnp672 (revL nthO cellB rev_app len_revL)

theorem nth_app_r : forall (A B : List Bool) (e : Nat), nthO (A ++ B) (A.length + e) = nthO B e
  | [], B, e => by rw [show ([] : List Bool).length + e = e from Nat.zero_add e]; rfl
  | x :: A, B, e => by
    have q : (x :: A).length + e = (A.length + e) + 1 := Nat.succ_add A.length e
    rw [q]
    exact nth_app_r A B e

theorem cell_hi (u s : List Bool) (e : Nat) : cellB (u ++ s) (s.length + e) = cellB u e := by
  show nthO (revL (u ++ s)) (s.length + e) = nthO (revL u) e
  rw [rev_app, <- len_revL s]
  exact nth_app_r (revL s) (revL u) e

theorem h2_of (u s : List Bool) (lo' n : Nat) (h : lo' + n = s.length) :
    forall e, e < u.length -> cellB (u ++ s) (lo' + n + e) = cellB u e :=
  fun e _ => by rw [h]; exact cell_hi u s e

end Found.Pnp1686

#print axioms Found.Pnp1686.nth_app_r
#print axioms Found.Pnp1686.cell_hi
#print axioms Found.Pnp1686.h2_of
