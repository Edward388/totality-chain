/-
  T330 piece 1853. found/Pnp1853 -- the node, pc, record and readout fields of an honest cone item
  (route (a)-2, PNP_MAP note 91 progress 510, completeness step H9d1e25-7r): when item i of the honest
  witness is itemF W (nthN L i) (pc i) (R i) (ro i) T (Pnp1849) with 8 T records of width W, the fields
  the soundness step reads at item position Qi = Q0 + W + i itemL are its node code (z_node), its pc
  code (z_pc), its records (z_rec) and its readouts (z_ro), by z_item (Pnp1851). Every read stays
  inside the field run (z_bound).

  z_bound, z_at, z_node, z_pc, z_rec, z_ro.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1851
import found.Pnp1726
import found.Pnp1430
import lib.Semi

namespace Found.Pnp1853

set_option autoImplicit false

open Found.Pnp774 (strAt)
open Found.Pnp1289 (rdL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1653 (AllW nthL putFs)
open Found.Pnp1654 (AllOut putAll)
open Found.Pnp1438 (itemL)
open Found.Pnp1849 (itemF itemF_len itemF_allW)
open Found.Pnp1850 (catF len_catF pos_item)

theorem z_bound (Q0 W n T ix t : Nat) (hi : ix < n) (ht : t < 2 + 10 * T) :
    Q0 + 1 * W + ix * itemL W T + t * W + W <= Q0 + (1 + n * (2 + 10 * T)) * W := by
  rw [<- pos_item Q0 W ix T t, Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [<- Nat.succ_mul]
  apply Nat.mul_le_mul_right
  show 1 + (ix * (2 + 10 * T) + t) + 1 <= 1 + n * (2 + 10 * T)
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt ht) _)
    (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul ix _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)))

theorem e10 (T : Nat) : 2 + 8 * T + 2 * T = 2 + 10 * T := by lib_nat

section
variable (xs : List (List Bool)) (k N W T : Nat) (g : Nat -> Bool) (cs : List (Prod Nat (List Bool)))
  (cnt : List Bool) (L : List Nat) (pc : Nat -> Nat) (R : Nat -> List (List Bool))
  (ro : Nat -> Nat -> Nat -> List Bool) (n Q0 : Nat)

theorem z_at
    (hs : forall p, p < N -> strAt xs k p = some (putAll cs (putFs Q0 W (cnt :: catF (fun i => itemF W (Found.Pnp1726.nthN L i) (pc i) (R i) (ro i) T) n) g) p))
    (hcnt : cnt.length = W) (hR : forall i, (R i).length = 8 * T) (hRw : forall i, AllW W (R i))
    (hro : forall i r e, (ro i r e).length = W)
    (ho : forall p, Q0 <= p -> p < Q0 + (cnt :: catF (fun i => itemF W (Found.Pnp1726.nthN L i) (pc i) (R i) (ro i) T) n).length * W -> AllOut p cs)
    (hNb : Q0 + (1 + n * (2 + 10 * T)) * W <= N) (ix t : Nat) (hi : ix < n) (ht : t < 2 + 10 * T) :
    rdL xs k (Q0 + 1 * W + ix * itemL W T + t * W) W [] = nthL (itemF W (Found.Pnp1726.nthN L ix) (pc ix) (R ix) (ro ix) T) t := by
  have hl : forall i, (itemF W (Found.Pnp1726.nthN L i) (pc i) (R i) (ro i) T).length = 2 + 10 * T := fun i => by
    rw [itemF_len, hR i]
    exact e10 T
  exact Found.Pnp1851.z_item xs k N W T g cs cnt _ n Q0 hs hcnt hl
    (fun i => itemF_allW W _ _ _ _ T (hRw i) (hro i)) ho ix t hi ht
    (Nat.le_trans (z_bound Q0 W n T ix t hi ht) hNb)

end

theorem e_rec (Q W i j : Nat) : itemP Q W + 8 * W * i + j * W = Q + (2 + (8 * i + j)) * W := by
  show Q + 1 * W + 1 * W + 8 * W * i + j * W = Q + (2 + (8 * i + j)) * W
  lib_nat

theorem lt_rec (T i j : Nat) (hi : i < T) (hj : j < 8) : 8 * i + j < 8 * T :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (8 * i))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 8 i).symm) (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)))

theorem le_8_10 (T : Nat) : 8 * T <= 10 * T := Nat.mul_le_mul_right T (Nat.le_of_ble_eq_true rfl)

theorem lt_ro (T r e : Nat) (hr : r < T) (he : e < 2) : 2 + 8 * T + 2 * r + e < 2 + 10 * T := by
  rw [Nat.add_assoc (2 + 8 * T), <- e10 T]
  apply Nat.add_lt_add_left
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left he (2 * r))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 r).symm) (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr)))

theorem lt0 (T : Nat) : 0 < 2 + 10 * T := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_add_right 2 _)
theorem lt1 (T : Nat) : 1 < 2 + 10 * T := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right 2 _)

section
variable (xs : List (List Bool)) (k W T : Nat) (L : List Nat) (pc : Nat -> Nat) (R : Nat -> List (List Bool))
  (ro : Nat -> Nat -> Nat -> List Bool) (n Q0 : Nat)

theorem z_node
    (Z : forall ix t, ix < n -> t < 2 + 10 * T -> rdL xs k (Q0 + 1 * W + ix * itemL W T + t * W) W [] =
      nthL (itemF W (Found.Pnp1726.nthN L ix) (pc ix) (R ix) (ro ix) T) t) (ix : Nat) (hi : ix < n) :
    fN xs k (Q0 + 1 * W + ix * itemL W T) W 0 = bitsW W (Found.Pnp1726.nthN L ix + 1) :=
  Z ix 0 hi (lt0 T)

theorem z_pc
    (Z : forall ix t, ix < n -> t < 2 + 10 * T -> rdL xs k (Q0 + 1 * W + ix * itemL W T + t * W) W [] =
      nthL (itemF W (Found.Pnp1726.nthN L ix) (pc ix) (R ix) (ro ix) T) t) (ix : Nat) (hi : ix < n) :
    fN xs k ((Q0 + 1 * W + ix * itemL W T) + 1 * W) W 0 = bitsW W (pc ix) := by
  show rdL xs k ((Q0 + 1 * W + ix * itemL W T) + 1 * W + 0 * W) W [] = _
  rw [Nat.zero_mul, Nat.add_zero]
  exact Z ix 1 hi (lt1 T)

theorem z_rec
    (Z : forall ix t, ix < n -> t < 2 + 10 * T -> rdL xs k (Q0 + 1 * W + ix * itemL W T + t * W) W [] =
      nthL (itemF W (Found.Pnp1726.nthN L ix) (pc ix) (R ix) (ro ix) T) t)
    (hR : forall i, (R i).length = 8 * T) (ix : Nat) (hi : ix < n) :
    forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * W + ix * itemL W T) W + 8 * W * i) W j = nthL (R ix) (8 * i + j) := by
  intro i hiT j hj
  show rdL xs k (itemP (Q0 + 1 * W + ix * itemL W T) W + 8 * W * i + j * W) W [] = _
  have hlt : 8 * i + j < 8 * T := lt_rec T i j hiT hj
  rw [e_rec, Z ix _ hi (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hlt (le_8_10 T)) 2)]
  exact Found.Pnp1849.itemF_rec W _ _ (R ix) (ro ix) T _ (by rw [hR ix]; exact hlt)

theorem z_ro
    (Z : forall ix t, ix < n -> t < 2 + 10 * T -> rdL xs k (Q0 + 1 * W + ix * itemL W T + t * W) W [] =
      nthL (itemF W (Found.Pnp1726.nthN L ix) (pc ix) (R ix) (ro ix) T) t)
    (hR : forall i, (R i).length = 8 * T) (ix : Nat) (hi : ix < n) (r e : Nat) (hr : r < T) (he : e < 2) :
    rdL xs k ((Q0 + 1 * W + ix * itemL W T) + (2 + 8 * T + 2 * r + e) * W) W [] = ro ix r e := by
  rw [Z ix _ hi (lt_ro T r e hr he)]
  have h := Found.Pnp1849.itemF_ro W (Found.Pnp1726.nthN L ix) (pc ix) (R ix) (ro ix) T r e hr he
  rw [hR ix] at h
  exact h

end

end Found.Pnp1853

#print axioms Found.Pnp1853.z_bound
#print axioms Found.Pnp1853.e10
#print axioms Found.Pnp1853.z_at
#print axioms Found.Pnp1853.e_rec
#print axioms Found.Pnp1853.lt_rec
#print axioms Found.Pnp1853.le_8_10
#print axioms Found.Pnp1853.lt_ro
#print axioms Found.Pnp1853.lt0
#print axioms Found.Pnp1853.lt1
#print axioms Found.Pnp1853.z_node
#print axioms Found.Pnp1853.z_pc
#print axioms Found.Pnp1853.z_rec
#print axioms Found.Pnp1853.z_ro
