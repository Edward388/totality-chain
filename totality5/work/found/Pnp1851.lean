/-
  T330 piece 1851. found/Pnp1851 -- the cone item fields read back from the honest witness (route
  (a)-2, PNP_MAP note 91 progress 508, completeness step H9d1e25-7p): the honest witness string carries
  the bit function putAll cs (putFs Q0 W (cnt :: catF Fi n) g): table cells cs over the count field and
  the item fields. When no table cell meets the field region, the checker's read of width W at
  Q0 + W + i itemL + t W returns field t of item i (z_item), by item_read (Pnp1655), the run layout
  catF_nth and pos_item (Pnp1850).

  allW_nth, z_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1850
import found.Pnp1655

namespace Found.Pnp1851

set_option autoImplicit false

open Found.Pnp774 (strAt)
open Found.Pnp1289 (rdL)
open Found.Pnp1653 (AllW nthL putFs)
open Found.Pnp1654 (AllOut putAll)
open Found.Pnp1438 (itemL)
open Found.Pnp1850 (catF len_catF catF_nth catF_allW pos_item)

theorem allW_nth (W : Nat) : forall (Fs : List (List Bool)) (t : Nat), AllW W Fs -> t < Fs.length ->
    (nthL Fs t).length = W
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, hw, _ => hw.1
  | _ :: Fs, t + 1, hw, h => allW_nth W Fs t hw.2 (Nat.lt_of_succ_lt_succ h)

theorem z_item (xs : List (List Bool)) (k N W T : Nat) (g : Nat -> Bool) (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool) (Fi : Nat -> List (List Bool)) (n Q0 : Nat)
    (hs : forall p, p < N -> strAt xs k p = some (putAll cs (putFs Q0 W (cnt :: catF Fi n) g) p))
    (hcnt : cnt.length = W) (hl : forall i, (Fi i).length = 2 + 10 * T) (hw : forall i, AllW W (Fi i))
    (ho : forall p, Q0 <= p -> p < Q0 + (cnt :: catF Fi n).length * W -> AllOut p cs)
    (i t : Nat) (hi : i < n) (ht : t < 2 + 10 * T)
    (hN : Q0 + 1 * W + i * itemL W T + t * W + W <= N) :
    rdL xs k (Q0 + 1 * W + i * itemL W T + t * W) W [] = nthL (Fi i) t := by
  have hall : AllW W (cnt :: catF Fi n) := ⟨hcnt, catF_allW W Fi hw n⟩
  have hlen : (catF Fi n).length = n * (2 + 10 * T) := len_catF Fi _ hl n
  have hlt : i * (2 + 10 * T) + t < (catF Fi n).length := by
    rw [hlen]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _)
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)))
  have hT : 1 + (i * (2 + 10 * T) + t) < (cnt :: catF Fi n).length := by
    rw [Nat.add_comm 1 _]
    exact Nat.succ_lt_succ hlt
  have hnth : nthL (cnt :: catF Fi n) (1 + (i * (2 + 10 * T) + t)) = nthL (Fi i) t := by
    rw [Nat.add_comm 1 _]
    exact catF_nth Fi _ hl n i t hi ht
  have hL : (nthL (cnt :: catF Fi n) (1 + (i * (2 + 10 * T) + t))).length = W :=
    allW_nth W _ _ hall hT
  rw [<- pos_item Q0 W i T t] at hN
  have h := Found.Pnp1655.item_read xs k N W g cs (cnt :: catF Fi n) Q0 (1 + (i * (2 + 10 * T) + t)) hs hall hT hL ho hN
  rw [pos_item Q0 W i T t, hnth] at h
  exact h

end Found.Pnp1851

#print axioms Found.Pnp1851.allW_nth
#print axioms Found.Pnp1851.z_item
