/-
  T330 piece 1561. found/Pnp1561 -- the count field hypothesis hlo from a table compare (route (a)-2,
  PNP_MAP note 91 progress 195, step (c3)): the bottom of the skeleton cell (w, r) of the table tbT
  (Pnp1415) is binV lo + 2^s binV hi with lo the s low bits (bot_tb, Pnp1545), whose segment index is
  binV hi (seg_hi, Pnp1537). So the hypothesis hlo of out_F2S (Pnp1498), segI(bottom) 2^s +
  binV (count field) = bottom, is the equality of the count field with the low bits lo of the cell
  (hlo_cell, hlo_tb): a compare of two table fields, of the kind the entry check makes (EqVAt,
  Pnp1535).

  hlo_cell, hlo_tb.
    * hlo_cell, hlo_tb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1545
import found.Pnp1537

namespace Found.Pnp1561

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)

/-- For a value lo + 2^s hi with s low bits, the count equation is the low part. -/
theorem hlo_cell (s c : Nat) (lo hi : List Bool) (hl : lo.length = s) (h : c = binV lo) :
    segI (pw 2 s) (binV lo + pw 2 s * binV hi) * pw 2 s + c = binV lo + pw 2 s * binV hi := by
  rw [Found.Pnp1537.seg_hi lo hi s hl, h, Nat.mul_comm (binV hi) (pw 2 s), Nat.add_comm]

/-- The count hypothesis hlo on the table skeleton from a compare with the low bits of the cell. -/
theorem hlo_tb (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K w r c : Nat) (hr : r < K)
    (hl : (tbT xs k psK s W W w r).1.length = s) (h : c = binV (tbT xs k psK s W W w r).1) :
    segI (pw 2 s) (nthP (skH s K (tbT xs k psK s W W) w) r).1 * pw 2 s + c =
      (nthP (skH s K (tbT xs k psK s W W) w) r).1 := by
  rw [Found.Pnp1545.bot_tb xs k psK s W K w r hr]
  exact hlo_cell s c _ _ hl h

end Found.Pnp1561

#print axioms Found.Pnp1561.hlo_cell
#print axioms Found.Pnp1561.hlo_tb
