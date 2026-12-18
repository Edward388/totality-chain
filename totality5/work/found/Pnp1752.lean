/-
  T330 piece 1752. found/Pnp1752 -- the predecessor list depends on the skeleton only up to the block
  (route (a)-2, PNP_MAP note 91 progress 401, completeness step H6z-7a): the predecessor list prH of
  block j + 1 (Pnp741) lists j and, for every register, the last block below j + 1 touching each of the
  two segments at the window base of block j + 1 (segT). It reads the skeleton at j + 1 (the window
  base) and below (lastH_loc, Pnp740), so two skeletons that agree on every block up to j + 1 give the
  same predecessor list (prH_congr). With the claimed predecessors equal to the table predecessors
  (prP_eq, Pnp1287) and the table equal to the true skeleton up to the bad block, the checker's
  predecessor list is the true one.

  segT_congr, prR_congr, prH_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp741

namespace Found.Pnp1752

set_option autoImplicit false

open Found.Pnp741 (segT prR prH)

theorem segT_congr (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (r i w j : Nat) (h : forall u, u <= w -> H u = H' u) :
    segT b H r i w j = segT b H' r i w j := by
  unfold segT
  rw [h w (Nat.le_refl w)]
  rw [Found.Pnp740.lastH_loc b H H' r _ w (fun m hm => h m (Nat.le_of_lt hm))]

theorem prR_congr (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (w j : Nat) (h : forall u, u <= w -> H u = H' u) :
    forall k, prR b H w j k = prR b H' w j k
  | 0 => rfl
  | r + 1 => by
    show prR b H w j r ++ [segT b H r 0 w j, segT b H r 1 w j] = prR b H' w j r ++ [segT b H' r 0 w j, segT b H' r 1 w j]
    rw [prR_congr b H H' w j h r, segT_congr b H H' r 0 w j h, segT_congr b H H' r 1 w j h]

theorem prH_congr (b k : Nat) (H H' : Nat -> List (Prod Nat Nat)) (j : Nat) (h : forall u, u <= j -> H u = H' u) :
    prH b k H j = prH b k H' j := by
  cases j with
  | zero => rfl
  | succ j =>
    show j :: prR b H (j + 1) j k = j :: prR b H' (j + 1) j k
    rw [prR_congr b H H' (j + 1) j h k]

end Found.Pnp1752

#print axioms Found.Pnp1752.segT_congr
#print axioms Found.Pnp1752.prR_congr
#print axioms Found.Pnp1752.prH_congr
