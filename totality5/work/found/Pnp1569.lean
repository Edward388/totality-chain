/-
  T330 piece 1569. found/Pnp1569 -- the offset hypothesis hoff from a table compare (route (a)-2,
  PNP_MAP note 91 progress 204, step (c3-b)): on the table skeleton (tbT, Pnp1415) the bottom of cell
  (w, r) is binV lo + 2^s binV hi with segment index binV hi (bot_tb of Pnp1545, seg_hi of Pnp1537).
  So the hypothesis segI(bottom of j + 1) 2^s = segI(bottom of u) 2^s + o of hsrc_ent / hsrc_off
  (Pnp1567, Pnp1568) is the equation o + 2^s hi_u = 2^s hi_(j+1) between the source field and the high
  fields of the two cells, a sum compare of table fields (hoff_tb).

  hoff_tb.
    * hoff_tb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1545
import found.Pnp1537

namespace Found.Pnp1569

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)

/-- The offset hypothesis from a sum compare of the source field with the high fields. -/
theorem hoff_tb (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K w u r o : Nat) (hr : r < K)
    (hl1 : (tbT xs k psK s W W w r).1.length = s) (hl2 : (tbT xs k psK s W W u r).1.length = s)
    (h : o + pw 2 s * binV (tbT xs k psK s W W u r).2.1 = pw 2 s * binV (tbT xs k psK s W W w r).2.1) :
    segI (pw 2 s) (nthP (skH s K (tbT xs k psK s W W) w) r).1 * pw 2 s =
      segI (pw 2 s) (nthP (skH s K (tbT xs k psK s W W) u) r).1 * pw 2 s + o := by
  rw [Found.Pnp1545.bot_tb xs k psK s W K w r hr, Found.Pnp1545.bot_tb xs k psK s W K u r hr,
    Found.Pnp1537.seg_hi _ _ s hl1, Found.Pnp1537.seg_hi _ _ s hl2,
    Nat.mul_comm (binV (tbT xs k psK s W W w r).2.1) (pw 2 s),
    Nat.mul_comm (binV (tbT xs k psK s W W u r).2.1) (pw 2 s), Nat.add_comm _ o]
  exact h.symm

end Found.Pnp1569

#print axioms Found.Pnp1569.hoff_tb
