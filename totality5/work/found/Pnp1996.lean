/-
  T330 piece 1996. found/Pnp1996 -- the cone item fields of the honest witness string read back (route
  (a)-2, concrete checker H10 step (iv), PNP_MAP note 91 progress 681): on honS (Pnp1989), field m of
  cone item i < n, read at Q0 + 1 W + i itemL W T + m W, is field m of Fi i (hon_item): the count field
  comes first, then the items of 2 + 8 T + 2 T fields each (catF_nth, Pnp1850; item_read, Pnp1655). In
  particular the node field of item i is its first field (hon_node: binV of it is u + 1 for an item
  itemF W u ..).

  itemL_eq, item_idx, hon_item, hon_node.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1989
import lib.Semi

namespace Found.Pnp1996

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1653 (AllW putFs nthL)
open Found.Pnp1654 (putAll)
open Found.Pnp1385 (bitsW)
open Found.Pnp1849 (itemF)
open Found.Pnp1850 (catF)
open Found.Pnp1438 (itemL)

theorem itemL_eq (W T : Nat) : itemL W T = (2 + 8 * T + 2 * T) * W := by
  show 1 * W + 1 * W + 8 * W * T + T * (2 * W) = (2 + 8 * T + 2 * T) * W
  lib_nat

theorem item_idx (Q0 W T i m L : Nat) (hL : L = 2 + 8 * T + 2 * T) :
    Q0 + 1 * W + i * itemL W T + m * W = Q0 + (i * L + m + 1) * W := by
  rw [itemL_eq, hL]
  lib_nat

theorem idx_lt (i m n L : Nat) (hi : i < n) (hm : m < L) : i * L + m + 1 <= n * L := by
  have h1 : i * L + m < i * L + L := Nat.add_lt_add_left hm _
  have h2 : i * L + L = (i + 1) * L := (Nat.succ_mul i L).symm
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi))

theorem hon_item (xs1 xsY : List (List Bool)) (k N W Q0 n j pcG T : Nat) (Fi : Nat -> List (List Bool))
    (recsG : List (List Bool)) (roG : Nat -> Nat -> List Bool)
    (hk : k < xs1.length) (hFl : forall i, (Fi i).length = 2 + 8 * T + 2 * T) (hFw : forall i, AllW W (Fi i))
    (hN : Q0 + 1 * W + n * itemL W T <= N) (i m : Nat) (hi : i < n) (hm : m < 2 + 8 * T + 2 * T) :
    rdL (Found.Pnp1989.honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) k (Q0 + 1 * W + i * itemL W T + m * W) W [] =
      nthL (Fi i) m := by
  have hc := Found.Pnp1850.catF_allW W Fi hFw n
  have hlen : (catF Fi n).length = n * (2 + 8 * T + 2 * T) := Found.Pnp1850.len_catF Fi _ hFl n
  have hle := idx_lt i m n (2 + 8 * T + 2 * T) hi hm
  have ht : i * (2 + 8 * T + 2 * T) + m < (catF Fi n).length := by rw [hlen]; exact hle
  rw [item_idx Q0 W T i m (2 + 8 * T + 2 * T) rfl]
  have hn : Q0 + (i * (2 + 8 * T + 2 * T) + m + 1) * W + W <= N := by
    have e1 : Q0 + (i * (2 + 8 * T + 2 * T) + m + 1) * W + W = Q0 + (i * (2 + 8 * T + 2 * T) + m + 1 + 1) * W := by lib_nat
    have e2 : Q0 + 1 * W + n * itemL W T = Q0 + (n * (2 + 8 * T + 2 * T) + 1) * W := by rw [itemL_eq]; lib_nat
    rw [e1]
    rw [e2] at hN
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.succ_le_succ hle)) Q0) hN
  have hr := Found.Pnp1655.item_read (Found.Pnp1989.honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) k N W
    (putFs (Q0 + 1 * W + n * itemL W T) W (itemF W j pcG recsG roG T) (Found.Pnp1985.yB xsY k)) []
    (bitsW W n :: catF Fi n) Q0 (i * (2 + 8 * T + 2 * T) + m + 1)
    (Found.Pnp1898.str_place xs1 k N (putAll [] (putFs Q0 W (bitsW W n :: catF Fi n)
      (putFs (Q0 + 1 * W + n * itemL W T) W (itemF W j pcG recsG roG T) (Found.Pnp1985.yB xsY k)))) hk) ⟨Found.Pnp1385.len_bitsW W n, hc⟩ (Nat.succ_lt_succ ht)
    (Found.Pnp1675.allW_nth W (catF Fi n) _ hc ht) (fun _ _ _ => True.intro) hn
  rw [hr]
  exact Found.Pnp1850.catF_nth Fi _ hFl n i m hi hm

theorem hon_node (xs1 xsY : List (List Bool)) (k N W Q0 n j pcG T : Nat) (Fi : Nat -> List (List Bool))
    (recsG : List (List Bool)) (roG : Nat -> Nat -> List Bool)
    (hk : k < xs1.length) (hFl : forall i, (Fi i).length = 2 + 8 * T + 2 * T) (hFw : forall i, AllW W (Fi i))
    (hN : Q0 + 1 * W + n * itemL W T <= N) (i : Nat) (hi : i < n)
    (u pc : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (hF : Fi i = itemF W u pc recs ro T)
    (hu : u + 1 < Found.Pnp1179.pw 2 W) :
    binV (rdL (Found.Pnp1989.honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG) k (Q0 + 1 * W + i * itemL W T + 0 * W) W []) =
      u + 1 := by
  rw [hon_item xs1 xsY k N W Q0 n j pcG T Fi recsG roG hk hFl hFw hN i 0 hi
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_trans (Nat.le_add_right 2 (8 * T)) (Nat.le_add_right _ _))), hF]
  exact Found.Pnp1385.binV_bitsW W (u + 1) hu

end Found.Pnp1996

#print axioms Found.Pnp1996.itemL_eq
#print axioms Found.Pnp1996.item_idx
#print axioms Found.Pnp1996.idx_lt
#print axioms Found.Pnp1996.hon_item
#print axioms Found.Pnp1996.hon_node
