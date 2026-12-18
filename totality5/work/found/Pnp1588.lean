/-
  T330 piece 1588. found/Pnp1588 -- the pre-check as a Boolean (route (a)-2, PNP_MAP note 91
  progress 226). offB: on the claim cell, an empty cell fails, a clear flag passes, and a set flag
  with tail L passes when the offset compare of OffChkAt (Pnp1583) holds for the high chunk of node L.
  coB: the count compare of CntChk2At (Pnp1586) and offB. Every case of the cell is written out.
  co_cnt and co_off: a true coB gives the count equation and, for a set flag, the offset equation in
  table form (co_hcnt, co_hoffc, Pnp1584), as required by pad_allCS (Pnp1576).

  offB, coB, co_cnt, co_off.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1587

namespace Found.Pnp1588

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1402 (eqzB)
open Found.Pnp1535 (eqV)
open Found.Pnp1415 (tbT cPos)

/-- The offset part on the claim cell. -/
def offB (xs : List (List Bool)) (k s W : Nat) (P1r o p : List Bool) : List Bool -> Bool
  | [] => false
  | false :: _ => true
  | true :: L => eqzB (addL false o (zB s ++ rdL xs k (binV (rA P1r L)) W [])) (zB s ++ rdL xs k (binV (rA P1r p)) W [])

/-- The whole pre-check of one register. -/
def coB (xs : List (List Bool)) (k s W : Nat) (P0r P1r o f p cell : List Bool) : Bool :=
  eqV f (rdL xs k (binV (rA P0r p)) s []) && offB xs k s W P1r o p cell

theorem and_l : forall (a b : Bool), (a && b) = true -> a = true
  | true, _, _ => rfl

theorem and_r : forall (a b : Bool), (a && b) = true -> b = true
  | true, _, h => h

/-- A passed pre-check gives the count equation. -/
theorem co_cnt (xs : List (List Bool)) (k s W : Nat) (psK : Nat -> List Bool) (r j : Nat) (P1r o f p cell : List Bool)
    (hp : binV p = j + 1) (h : coB xs k s W (psK r) P1r o f p cell = true) :
    eqV f (rdL xs k (cPos psK (j + 1) r) s []) = true :=
  Found.Pnp1584.co_hcnt xs k s psK r j p f hp (and_l _ _ h)

/-- A passed pre-check with a set flag gives the offset equation. -/
theorem co_off (xs : List (List Bool)) (k s W : Nat) (psK : Nat -> List Bool) (r : Nat) (P1r o f p L : List Bool)
    (hl : P1r.length = (psK r).length) (hv : Found.Pnp676.val P1r = Found.Pnp676.val (psK r) + s)
    (h : coB xs k s W (psK r) P1r o f p (true :: L) = true) :
    binV o + pw 2 s * binV (tbT xs k psK s W W (binV L) r).2.1 =
      pw 2 s * binV (tbT xs k psK s W W (binV p) r).2.1 :=
  Found.Pnp1584.co_hoffc xs k psK s W r P1r o p L hl hv (and_r _ _ h)

end Found.Pnp1588

#print axioms Found.Pnp1588.and_l
#print axioms Found.Pnp1588.and_r
#print axioms Found.Pnp1588.co_cnt
#print axioms Found.Pnp1588.co_off
