/-
  T330 piece 1700. found/Pnp1700 -- value table cells of fixed width (route (a)-2, PNP_MAP note 91
  progress 349, completeness step H6s-7a): a value table cell holds a node value (a list of cells) in
  the two-bit code encC (Pnp1317), padded with none cells (code 00) to h cells, so the cell has width
  W = 2 h whatever the node value (padV, len_padV, when the value has at most h cells). The readout
  check accepts the padded own value (readout_true, Pnp1688, takes any number k' of none cells); a
  cell of the padded value within the value is unchanged (nth_padV), so a padded source value is read
  like the value itself.

  padV, len_padV, nth_padV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1347
import found.Pnp1339
import found.Pnp1316
import found.Pnp1449

namespace Found.Pnp1700

set_option autoImplicit false

open Found.Pnp731 (nthC)
open Found.Pnp1317 (encC)
open Found.Pnp1346 (nN appO)

/-- A node value padded with none cells to h cells. -/
def padV (h : Nat) (L : List (Option Bool)) : List (Option Bool) := appO L (nN (h - L.length))

theorem len_padV (h : Nat) (L : List (Option Bool)) (hl : L.length <= h) : (encC (padV h L)).length = h + h := by
  obtain ⟨d, hd⟩ := Found.Pnp1449.le_ex hl
  rw [Found.Pnp1339.len_encC]
  show 2 * (appO L (nN (h - L.length))).length = h + h
  rw [Found.Pnp1347.len_appO, Found.Pnp1347.len_nN, hd, Found.Pnp1316.add_sub_l, Nat.two_mul]

theorem nth_padV (h : Nat) (L : List (Option Bool)) (e : Nat) (he : e < L.length) : nthC (padV h L) e = nthC L e :=
  Found.Pnp1347.nth_appL L _ e he

end Found.Pnp1700

#print axioms Found.Pnp1700.len_padV
#print axioms Found.Pnp1700.nth_padV
