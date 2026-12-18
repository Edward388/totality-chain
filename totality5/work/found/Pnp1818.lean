/-
  T330 piece 1818. found/Pnp1818 -- slot pointers of the node layout are offsets (route (a)-2, PNP_MAP
  note 91 progress 475, completeness step H9d1e21-1): the honest node layout puts the slots of register
  i at the constant offsets bin Lp o (o = i B, i B + s, ...; honI_item3, Pnp1712). The pointer
  rA (bin Lp o) l of a key l has the value o + 2^Lp binV l (binV_rA, Pnp1343, with val_bin and len_bin
  of Pnp686) whenever o < 2^Lp (slot_val), so the slot at offset o + d is the slot at o shifted by d
  (slot_shift). With the table key psK i = bin Lp (i B) the low start cell of tbT (Pnp1415) is the K0
  slot and the high start cell, at + s, is the P1 = Hh slot, so sk_key (Pnp1817) reads them.

  slot_val, slot_shift.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1817
import found.Pnp1343

namespace Found.Pnp1818

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1294 (rA)
open Found.Pnp676 (p2)
open Found.Pnp686 (bin)

theorem slot_val (Lp o : Nat) (l : List Bool) (ho : o < p2 Lp) : binV (rA (bin Lp o) l) = o + p2 Lp * binV l := by
  rw [Found.Pnp1343.binV_rA, Found.Pnp686.val_bin Lp o ho, Found.Pnp686.len_bin]

theorem slot_shift (Lp o d : Nat) (l : List Bool) (hod : o + d < p2 Lp) :
    binV (rA (bin Lp (o + d)) l) = binV (rA (bin Lp o) l) + d := by
  have ho : o < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right o d) hod
  rw [slot_val Lp (o + d) l hod, slot_val Lp o l ho, Nat.add_right_comm]

end Found.Pnp1818

#print axioms Found.Pnp1818.slot_val
#print axioms Found.Pnp1818.slot_shift
