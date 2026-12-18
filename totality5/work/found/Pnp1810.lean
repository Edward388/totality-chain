/-
  T330 piece 1810. found/Pnp1810 -- the length field of the table fact is forced (route (a)-2,
  PNP_MAP note 91 progress 467, completeness step H9d1e13): the table fact TabS (Pnp1807) of register r
  at node w holds the length field n with lowS + n = beta, so n is the distance from the segment bottom
  to the window bottom and any other n' with lowS + n' = beta is the same (n_uniq, by add_cancel_l_eq
  of Pnp101). So the table fact the goal check of w leaves at its own fields carries over to an item of
  block w with any length field that meets the window bottom and the same offset field (tab_move): the
  offset field is the one the soundness argument fixes by choosing, for the goal block w, a z whose
  item fields are the honest ones.

  n_uniq, tab_move.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1807
import found.Pnp101

namespace Found.Pnp1810

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS)
open Found.Pnp1807 (TabS)

theorem n_uniq (a n n' bt : Nat) (h : a + n = bt) (h' : a + n' = bt) : n = n' :=
  Found.Pnp101.add_cancel_l_eq (h.trans h'.symm)

theorem tab_move (xs : List (List Bool)) (k W : Nat) (psC ps jv : List Bool) (mw : Nat) (xw : List (List Bool))
    (p : List IIns) (b sz : Nat) (c : Cfg) (r w n n' kk : Nat)
    (hT : TabS xs k W psC ps jv mw xw p b sz c r w n kk)
    (hn' : lowS mw xw p b sz c r w + n' = beta mw xw p b sz c r w) :
    TabS xs k W psC ps jv mw xw p b sz c r w n' kk := by
  have e : n = n' := n_uniq _ n n' _ hT.2.2.2.2.1 hn'
  rw [<- e]
  exact hT

end Found.Pnp1810

#print axioms Found.Pnp1810.n_uniq
#print axioms Found.Pnp1810.tab_move
