/-
  T330 piece 1655. found/Pnp1655 -- the honest witness as table cells over item fields (route (a)-2,
  PNP_MAP note 91 progress 299, completeness step H4c): the honest witness bit function is putAll cs
  (putFs Q0 W Fs g): the table cells cs (pointer cells of y and of z, pairwise disjoint) over the item
  fields Fs from Q0. A table cell placed as rA l [] is read back as l (tab_cell), and an item field is
  read back when no table cell meets the item region (item_cell). With Pnp1651.rdL_of these are the
  values the check reads on the string mkF f 0 n.

  tab_cell, item_cell, tab_read, item_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1653
import found.Pnp1654

namespace Found.Pnp1655

set_option autoImplicit false

open Found.Pnp774 (strAt)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1651 (rdF rdL_of)
open Found.Pnp1652 (Agree agree_congr cell_val)
open Found.Pnp1653 (AllW nthL putFs fld_agree)
open Found.Pnp1654 (PD ElemC AllOut putAll putAll_out readC)

/-- A table cell is read back. -/
theorem tab_cell (h : Nat -> Bool) (cs : List (Prod Nat (List Bool))) (a : Nat) (l : List Bool) (hp : PD cs)
    (he : ElemC (a, rA l []) cs) : rdF (putAll cs h) a l.length [] = l :=
  cell_val (putAll cs h) a l (readC h (a, rA l []) cs hp he)

/-- An item field is read back when no table cell meets the item region. -/
theorem item_cell (W : Nat) (g : Nat -> Bool) (cs : List (Prod Nat (List Bool))) (Fs : List (List Bool)) (Q0 t : Nat)
    (hw : AllW W Fs) (ht : t < Fs.length) (hl : (nthL Fs t).length = W)
    (ho : forall p, Q0 <= p -> p < Q0 + Fs.length * W -> AllOut p cs) :
    rdF (putAll cs (putFs Q0 W Fs g)) (Q0 + t * W) W [] = nthL Fs t := by
  have ag := fld_agree W g Fs Q0 t hw ht
  have ag2 : Agree (putAll cs (putFs Q0 W Fs g)) (Q0 + t * W) (rA (nthL Fs t) []) := by
    apply agree_congr (putFs Q0 W Fs g) _ _ _ _ ag
    intro p a b
    apply putAll_out (putFs Q0 W Fs g) p cs
    apply ho p (Nat.le_trans (Nat.le_add_right Q0 (t * W)) a)
    have lb : (rA (nthL Fs t) []).length = W := (Found.Pnp1653.len_rA0 _).trans hl
    rw [lb] at b
    apply Nat.lt_of_lt_of_le b
    have e : Q0 + t * W + W = Q0 + (t + 1) * W := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [e]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right W ht) Q0
  have h := cell_val _ _ (nthL Fs t) ag2
  rw [hl] at h
  exact h

/-- On a string written as the bit function f, a table cell is read back. -/
theorem tab_read (xs : List (List Bool)) (k n : Nat) (h : Nat -> Bool) (cs : List (Prod Nat (List Bool)))
    (hs : forall p, p < n -> strAt xs k p = some (putAll cs h p)) (a : Nat) (l : List Bool) (hp : PD cs)
    (he : ElemC (a, rA l []) cs) (hn : a + l.length <= n) : rdL xs k a l.length [] = l :=
  (rdL_of xs k (putAll cs h) n hs l.length a [] hn).trans (tab_cell h cs a l hp he)

/-- On a string written as the bit function f, an item field is read back. -/
theorem item_read (xs : List (List Bool)) (k n W : Nat) (g : Nat -> Bool) (cs : List (Prod Nat (List Bool)))
    (Fs : List (List Bool)) (Q0 t : Nat)
    (hs : forall p, p < n -> strAt xs k p = some (putAll cs (putFs Q0 W Fs g) p))
    (hw : AllW W Fs) (ht : t < Fs.length) (hl : (nthL Fs t).length = W)
    (ho : forall p, Q0 <= p -> p < Q0 + Fs.length * W -> AllOut p cs) (hn : Q0 + t * W + W <= n) :
    rdL xs k (Q0 + t * W) W [] = nthL Fs t :=
  (rdL_of xs k _ n hs W (Q0 + t * W) [] hn).trans (item_cell W g cs Fs Q0 t hw ht hl ho)

end Found.Pnp1655

#print axioms Found.Pnp1655.tab_cell
#print axioms Found.Pnp1655.item_cell
#print axioms Found.Pnp1655.tab_read
#print axioms Found.Pnp1655.item_read
