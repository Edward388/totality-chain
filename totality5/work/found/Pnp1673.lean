/-
  T330 piece 1673. found/Pnp1673 -- the honest record fields in the item field list (route (a)-2,
  PNP_MAP note 91 progress 322, completeness step H6e): an item at Q has its fields one after another
  in width W: the block number, the pc, then the eight fields of each record (from itemP Q W =
  Q + 2W, Pnp1437). So field j of record i is item field 2 + 8 i + j (rec_pos), and when the string
  reads the item fields Fs from Q, the record check reads them (rec_read). wacc_place: if the item
  fields of record i are the eight honest fields of rec_fields (Pnp1671) in the order k0, n1, k1, n2,
  D0, D1, g, g3, and both claim cells decode, the window record check wAccN accepts.

  rec_pos, rec_read, wacc_place.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1660
import found.Pnp1653
import found.Pnp1437

namespace Found.Pnp1673

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1357 (fixC)
open Found.Pnp1430 (wAccN fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1653 (nthL)
open Found.Pnp1405 (cntZ)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)

theorem rec_pos (Q W i j : Nat) : itemP Q W + 8 * W * i + j * W = Q + (2 + 8 * i + j) * W := by
  show Q + 1 * W + 1 * W + 8 * W * i + j * W = Q + (2 + 8 * i + j) * W
  lib_nat

theorem rec_read (xs : List (List Bool)) (k Q W i j : Nat) (Fs : List (List Bool))
    (hr : rdL xs k (Q + (2 + 8 * i + j) * W) W [] = nthL Fs (2 + 8 * i + j)) :
    fN xs k (itemP Q W + 8 * W * i) W j = nthL Fs (2 + 8 * i + j) := by
  show rdL xs k (itemP Q W + 8 * W * i + j * W) W [] = _
  rw [rec_pos]; exact hr

theorem wacc_place (xs : List (List Bool)) (k s W Q i : Nat) (p : List Bool) (ps0 ps1 ps2 c0 c1 h : List Bool)
    (Fs : List (List Bool)) (f0 f1 : List Bool)
    (hr : forall j, j < 8 -> rdL xs k (Q + (2 + 8 * i + j) * W) W [] = nthL Fs (2 + 8 * i + j))
    (h0 : fixC (rdL xs k (binV (rA c0 p)) W []) = some f0) (h1 : fixC (rdL xs k (binV (rA c1 p)) W []) = some f1)
    (s0 : skZ0 (rdL xs k (binV (rA c0 p)) W []) (nthL Fs (2 + 8 * i + 4)) (rdL xs k (binV (rA h f0)) W [])
      (rdL xs k (binV (rA ps1 p)) W []) (rdL xs k (binV (rA ps0 p)) s []) (nthL Fs (2 + 8 * i + 0)) = true)
    (s1 : (Found.Pnp1354.allF (nthL Fs (2 + 8 * i + 3)) || skZ1 (rdL xs k (binV (rA c1 p)) W []) (nthL Fs (2 + 8 * i + 5))
      (rdL xs k (binV (rA ps1 p)) W []) (rdL xs k (binV (rA h f1)) W []) (rdL xs k (binV (rA ps0 p)) s [])
      (nthL Fs (2 + 8 * i + 2)) || Found.Pnp1665.skA (rdL xs k (binV (rA c1 p)) W []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA h f1)) W []) (rdL xs k (binV (rA ps0 p)) s []) (nthL Fs (2 + 8 * i + 2))) = true)
    (c : cntZ (rdL xs k (binV (rA ps0 p)) s []) (nthL Fs (2 + 8 * i + 1)) (nthL Fs (2 + 8 * i + 3))
      (nthL Fs (2 + 8 * i + 6)) (nthL Fs (2 + 8 * i + 7)) (rdL xs k (binV (rA ps2 p)) W []) = true) :
    wAccN xs k s W p (itemP Q W + 8 * W * i) ps0 ps1 ps2 c0 c1 h = true := by
  have R : forall j, j < 8 -> fN xs k (itemP Q W + 8 * W * i) W j = nthL Fs (2 + 8 * i + j) :=
    fun j hj => rec_read xs k Q W i j Fs (hr j hj)
  apply Found.Pnp1660.wacc_of xs k s W p _ ps0 ps1 ps2 c0 c1 h f0 f1 h0 h1
  · rw [R 4 (Nat.le_of_ble_eq_true rfl), R 0 (Nat.le_of_ble_eq_true rfl)]; exact s0
  · rw [R 3 (Nat.le_of_ble_eq_true rfl), R 5 (Nat.le_of_ble_eq_true rfl), R 2 (Nat.le_of_ble_eq_true rfl)]; exact s1
  · rw [R 1 (Nat.le_of_ble_eq_true rfl), R 3 (Nat.le_of_ble_eq_true rfl), R 6 (Nat.le_of_ble_eq_true rfl),
      R 7 (Nat.le_of_ble_eq_true rfl)]; exact c

end Found.Pnp1673

#print axioms Found.Pnp1673.rec_pos
#print axioms Found.Pnp1673.rec_read
#print axioms Found.Pnp1673.wacc_place
