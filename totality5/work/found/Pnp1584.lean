/-
  T330 piece 1584. found/Pnp1584 -- the pre-check conclusions in table form (route (a)-2, PNP_MAP note 91
  progress 220, step (c3)). No tape here: the high chunk read by HiAt (Pnp1581) at the shifted slot bits P1 r
  (length of psK r, value val (psK r) + s) is the middle field of the skeleton table cell (tbT, Pnp1415).
  pos_P1: binV (rA P1r p) = cPos psK (binV p) r + s. hi_tbT: the read chunk is (tbT ... (binV p) r).2.1.
  co_hoffc: the offset compare that OffChkAt (Pnp1583) accepts gives the hoffc equation of pad_allCS
  (Pnp1576) for the claimed node binV L and the node binV p. co_hcnt: the count compare of CntChkAt
  (Pnp1580) gives the hcnt equation (cnt_hcnt).

  pos_P1, hi_tbT, co_hoffc, co_hcnt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1583
import found.Pnp1580
import found.Pnp1578

namespace Found.Pnp1584

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1402 (eqzB)
open Found.Pnp1535 (eqV)
open Found.Pnp1415 (tbT cPos)

/-- The pointer made from the shifted slot bits is the cell position plus s. -/
theorem pos_P1 (psK : Nat -> List Bool) (s r : Nat) (P1r p : List Bool)
    (hl : P1r.length = (psK r).length) (hv : Found.Pnp676.val P1r = Found.Pnp676.val (psK r) + s) :
    binV (rA P1r p) = cPos psK (binV p) r + s := by
  rw [Found.Pnp1343.binV_rA, hl, hv]
  exact Nat.add_right_comm _ _ _

/-- The chunk read at the shifted slot bits is the middle field of the table cell. -/
theorem hi_tbT (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W r : Nat) (P1r p : List Bool)
    (hl : P1r.length = (psK r).length) (hv : Found.Pnp676.val P1r = Found.Pnp676.val (psK r) + s) :
    rdL xs k (binV (rA P1r p)) W [] = (tbT xs k psK s W W (binV p) r).2.1 := by
  rw [pos_P1 psK s r P1r p hl hv]; rfl

/-- The accepted offset compare gives the hoffc equation on table fields. -/
theorem co_hoffc (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W r : Nat) (P1r o p L : List Bool)
    (hl : P1r.length = (psK r).length) (hv : Found.Pnp676.val P1r = Found.Pnp676.val (psK r) + s)
    (h : eqzB (addL false o (zB s ++ rdL xs k (binV (rA P1r L)) W []))
      (zB s ++ rdL xs k (binV (rA P1r p)) W []) = true) :
    binV o + pw 2 s * binV (tbT xs k psK s W W (binV L) r).2.1 =
      pw 2 s * binV (tbT xs k psK s W W (binV p) r).2.1 := by
  rw [← hi_tbT xs k psK s W r P1r L hl hv, ← hi_tbT xs k psK s W r P1r p hl hv]
  exact Found.Pnp1583.offchk_hoffc s o _ _ h

/-- The accepted count compare gives the hcnt equation. -/
theorem co_hcnt (xs : List (List Bool)) (k s : Nat) (psK : Nat -> List Bool) (r j : Nat) (p f : List Bool)
    (hp : binV p = j + 1) (h : eqV f (rdL xs k (binV (rA (psK r) p)) s []) = true) :
    eqV f (rdL xs k (cPos psK (j + 1) r) s []) = true :=
  Found.Pnp1580.cnt_hcnt xs k s psK r j p f hp h

end Found.Pnp1584

#print axioms Found.Pnp1584.pos_P1
#print axioms Found.Pnp1584.hi_tbT
#print axioms Found.Pnp1584.co_hoffc
#print axioms Found.Pnp1584.co_hcnt
