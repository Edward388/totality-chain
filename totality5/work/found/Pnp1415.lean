/-
  T330 piece 1415. found/Pnp1415 -- the skeleton table on the tape (route (a)-2, step (viii), PNP_MAP
  note 91 progress 80): the cells lie in string k at the pointers of Pnp1343: cell (w, r) at
  cPos psK w r = val (psK r) + 2^|psK r| w for constant slot bits psK r, so the checker reaches it by
  pushing psK r on the node number (cPos_rA); the three chunks have widths s, wh, L. tbT reads them (three
  chunks of widths s, wh, L), so the skeleton of the certificate is skH s K (tbT ...) (Pnp1387).
  tbT_H: for r < K the start and length of register r at node w are binV low + 2^|low| binV hi and
  binV lb for the three chunks read by cell_run (Pnp1414) at that position, and |low| = s; these are
  the hypotheses hlo and hlb of fldZ_win (Pnp1410)).

  cPos, tbT; cPos_rA, tbT_H.
    * cPos, tbT; cPos_rA, tbT_H.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1414
import found.Pnp1339
import found.Pnp1343

namespace Found.Pnp1415

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp740 (nthP)
open Found.Pnp1289 (rdL)
open Found.Pnp1387 (Cell skH skH_cell)

/-- The position of cell (w, r): the pointer made from the node number w and the slot bits psK r. -/
def cPos (psK : Nat -> List Bool) (w r : Nat) : Nat := Found.Pnp676.val (psK r) + Found.Pnp676.p2 (psK r).length * w

theorem cPos_rA (psK : Nat -> List Bool) (r : Nat) (jv : List Bool) :
    binV (Found.Pnp1294.rA (psK r) jv) = cPos psK (binV jv) r := Found.Pnp1343.binV_rA (psK r) jv

/-- The skeleton table read off string k. -/
def tbT (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L : Nat) (w r : Nat) : Cell :=
  (rdL xs k (cPos psK w r) s [], rdL xs k (cPos psK w r + s) wh [],
    rdL xs k (cPos psK w r + s + wh) L [])

theorem tbT_H (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L K w r : Nat) (hr : r < K) :
    (nthP (skH s K (tbT xs k psK s wh L) w) r).1 =
      binV (rdL xs k (cPos psK w r) s []) +
        pw 2 (rdL xs k (cPos psK w r) s []).length *
          binV (rdL xs k (cPos psK w r + s) wh []) /\
    (nthP (skH s K (tbT xs k psK s wh L) w) r).2 = binV (rdL xs k (cPos psK w r + s + wh) L []) /\
    (rdL xs k (cPos psK w r) s []).length = s := by
  have hl := Found.Pnp1339.len_rdL xs k (cPos psK w r) s
  rw [skH_cell s K _ w r hr, hl]
  exact ⟨rfl, rfl, rfl⟩

end Found.Pnp1415

#print axioms Found.Pnp1415.cPos_rA
#print axioms Found.Pnp1415.tbT_H
