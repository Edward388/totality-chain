/-
  T330 piece 1675. found/Pnp1675 -- an item inside the whole field list (route (a)-2, PNP_MAP note 91
  progress 324, completeness step H6g): the honest z holds the field list pre ++ Fi ++ rest from Q0
  in width W; the item fields Fi start at Q = Q0 + |pre| W. allW_nth: every field of a width-W list
  has width W. item_fld_read: field m < |Fi| of the item is read at Q + m W (from item_read, Pnp1655).
  rec_hr: with Fi = a :: b :: recs, the hypothesis of wacc_place (Pnp1673) for record i < n of
  |recs| = 8 n, field j < 8; rec_nth: that field is nthL recs (8 i + j).

  allW_nth, nthL_mid, pos_eq, item_fld_read, rec_hr, rec_nth.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1655
import found.Pnp1674

namespace Found.Pnp1675

set_option autoImplicit false

open Found.Pnp774 (strAt)
open Found.Pnp1289 (rdL)
open Found.Pnp1653 (AllW nthL putFs)
open Found.Pnp1654 (AllOut putAll)
open Found.Pnp1674 (len_appL nthL_app_l nthL_app_r allW_app)

theorem allW_nth (W : Nat) : forall (Fs : List (List Bool)) (t : Nat), AllW W Fs -> t < Fs.length -> (nthL Fs t).length = W
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, hw, _ => hw.1
  | _ :: Fs, t + 1, hw, h => allW_nth W Fs t hw.2 (Nat.lt_of_succ_lt_succ h)

theorem nthL_mid (pre Fi rest : List (List Bool)) (m : Nat) (hm : m < Fi.length) :
    nthL (pre ++ (Fi ++ rest)) (pre.length + m) = nthL Fi m :=
  (nthL_app_r pre (Fi ++ rest) m).trans (nthL_app_l Fi rest m hm)

theorem pos_eq (Q0 t0 m W : Nat) : Q0 + t0 * W + m * W = Q0 + (t0 + m) * W := by
  lib_nat

/-- A field of an item in the whole field list is read back. -/
theorem item_fld_read (xs : List (List Bool)) (k n W : Nat) (g : Nat -> Bool) (cs : List (Prod Nat (List Bool)))
    (pre Fi rest : List (List Bool)) (Q0 m : Nat)
    (hs : forall p, p < n -> strAt xs k p = some (putAll cs (putFs Q0 W (pre ++ (Fi ++ rest)) g) p))
    (hw : AllW W (pre ++ (Fi ++ rest))) (hm : m < Fi.length)
    (ho : forall p, Q0 <= p -> p < Q0 + (pre ++ (Fi ++ rest)).length * W -> AllOut p cs)
    (hn : Q0 + (pre.length + m) * W + W <= n) :
    rdL xs k (Q0 + pre.length * W + m * W) W [] = nthL Fi m := by
  have ht : pre.length + m < (pre ++ (Fi ++ rest)).length := by
    rw [len_appL, len_appL]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)) _
  rw [pos_eq, <- nthL_mid pre Fi rest m hm]
  exact Found.Pnp1655.item_read xs k n W g cs _ Q0 (pre.length + m) hs hw ht (allW_nth W _ _ hw ht) ho hn

/-- The read hypothesis of wacc_place for an honest item. -/
theorem rec_hr (xs : List (List Bool)) (k n W : Nat) (g : Nat -> Bool) (cs : List (Prod Nat (List Bool)))
    (pre rest recs : List (List Bool)) (a b : List Bool) (Q0 i j : Nat)
    (hs : forall p, p < n -> strAt xs k p = some (putAll cs (putFs Q0 W (pre ++ ((a :: b :: recs) ++ rest)) g) p))
    (hw : AllW W (pre ++ ((a :: b :: recs) ++ rest))) (hm : 2 + 8 * i + j < (a :: b :: recs).length)
    (ho : forall p, Q0 <= p -> p < Q0 + (pre ++ ((a :: b :: recs) ++ rest)).length * W -> AllOut p cs)
    (hn : Q0 + (pre.length + (2 + 8 * i + j)) * W + W <= n) :
    rdL xs k (Q0 + pre.length * W + (2 + 8 * i + j) * W) W [] = nthL (a :: b :: recs) (2 + 8 * i + j) :=
  item_fld_read xs k n W g cs pre (a :: b :: recs) rest Q0 _ hs hw hm ho hn

/-- Field 2 + 8 i + j of an item a :: b :: recs is field 8 i + j of recs. -/
theorem rec_nth (a b : List Bool) (recs : List (List Bool)) (i j : Nat) :
    nthL (a :: b :: recs) (2 + 8 * i + j) = nthL recs (8 * i + j) := by
  have e := nthL_app_r [a, b] recs (8 * i + j)
  rw [show [a, b].length + (8 * i + j) = 2 + 8 * i + j from (Nat.add_assoc 2 (8 * i) j).symm] at e
  exact e

end Found.Pnp1675

#print axioms Found.Pnp1675.allW_nth
#print axioms Found.Pnp1675.nthL_mid
#print axioms Found.Pnp1675.pos_eq
#print axioms Found.Pnp1675.item_fld_read
#print axioms Found.Pnp1675.rec_hr
#print axioms Found.Pnp1675.rec_nth
