/-
  T330 piece 1850. found/Pnp1850 -- the item fields of the honest witness in one run (route (a)-2,
  PNP_MAP note 91 progress 507, completeness step H9d1e25-7o): the honest witness lists after its count
  field the fields of the cone items one after another (catF). When every item has L fields, field t of
  item i is field i L + t of the run (catF_nth) and every field has width W when every item's fields do
  (catF_allW). With L = 2 + 10 T and the count field first, field 1 + i L + t sits at
  Q0 + W + i itemL + t W, the position the checker reads for item i (pos_item).

  catF; len_catF, catF_nth, catF_allW, pos_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1849
import found.Pnp1438
import lib.Semi

namespace Found.Pnp1850

set_option autoImplicit false

open Found.Pnp1653 (AllW nthL)
open Found.Pnp1849 (len_app' nthL_app1 nthL_app2 allW_app)
open Found.Pnp1438 (itemL)

/-- The fields of items 0, ..., n - 1 one after another. -/
def catF (Fi : Nat -> List (List Bool)) : Nat -> List (List Bool)
  | 0 => []
  | n + 1 => catF Fi n ++ Fi n

theorem len_catF (Fi : Nat -> List (List Bool)) (L : Nat) (hl : forall i, (Fi i).length = L) :
    forall n, (catF Fi n).length = n * L
  | 0 => (Nat.zero_mul L).symm
  | n + 1 => by
    show (catF Fi n ++ Fi n).length = (n + 1) * L
    rw [len_app', len_catF Fi L hl n, hl n, Nat.succ_mul]

theorem catF_nth (Fi : Nat -> List (List Bool)) (L : Nat) (hl : forall i, (Fi i).length = L) :
    forall n i t, i < n -> t < L -> nthL (catF Fi n) (i * L + t) = nthL (Fi i) t
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, t, hi, ht => by
    show nthL (catF Fi n ++ Fi n) (i * L + t) = nthL (Fi i) t
    cases Nat.lt_or_ge i n with
    | inl hlt =>
      have hb : i * L + t < (catF Fi n).length := by
        rw [len_catF Fi L hl n]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht (i * L))
          (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i L).symm) (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)))
      rw [nthL_app1 _ _ _ hb]
      exact catF_nth Fi L hl n i t hlt ht
    | inr hge =>
      have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      rw [hin]
      have e : n * L + t = (catF Fi n).length + t := by rw [len_catF Fi L hl n]
      rw [e, nthL_app2]

theorem catF_allW (W : Nat) (Fi : Nat -> List (List Bool)) (hw : forall i, AllW W (Fi i)) :
    forall n, AllW W (catF Fi n)
  | 0 => trivial
  | n + 1 => allW_app W _ _ (catF_allW W Fi hw n) (hw n)

theorem pos_gen (Q0 W i T t : Nat) :
    Q0 + (1 + (i * (2 + 10 * T) + t)) * W = Q0 + 1 * W + i * (1 * W + 1 * W + 8 * W * T + T * (2 * W)) + t * W := by
  lib_nat

theorem pos_item (Q0 W i T t : Nat) :
    Q0 + (1 + (i * (2 + 10 * T) + t)) * W = Q0 + 1 * W + i * itemL W T + t * W :=
  pos_gen Q0 W i T t

end Found.Pnp1850

#print axioms Found.Pnp1850.len_catF
#print axioms Found.Pnp1850.catF_nth
#print axioms Found.Pnp1850.catF_allW
#print axioms Found.Pnp1850.pos_gen
#print axioms Found.Pnp1850.pos_item
