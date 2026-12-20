/-
  T330 piece 2075. found/Pnp2075 -- cone nodes are at most the cone root (route (a)-2, concrete
  checker H10 step (iv), discharging the node bounds of the bounded claim check rebuild): every node
  needed by node j is at most j when predecessors are smaller (need_le), so every cone element is at
  most its root (cone_le); a bound on the elements of a list bounds every entry nthN (nth_le_of) and
  survives predL (predL_le), so every entry of predL (coneL pr J j) is at most j (cone_nth). These give
  the item node bounds hjBc and hpBc of the rebuilt checker step (Pnp2074) for the honest cone.

  need_le, cone_le, nth_le_of, predL_le, cone_nth.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1732

namespace Found.Pnp2075

set_option autoImplicit false

open Found.Pnp1280 (Need)
open Found.Pnp1726 (nthN)
open Found.Pnp1731 (predL)

theorem need_le (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (x : Nat) (h : Need pr J j x) : x <= j := by
  induction h with
  | root => exact Nat.le_refl j
  | step i u _ _ hu _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hpr i u hu) ih)

theorem cone_le (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (x : Nat) (hx : x ∈ Found.Pnp1281.coneL pr J j) : x <= j :=
  need_le pr J j hpr x (Found.Pnp1281.cone_need pr J j _ [] (fun _ h => nomatch h) x hx)

theorem nth_le_of (B : Nat) : forall (l : List Nat), (forall x, x ∈ l -> x <= B) -> forall i, nthN l i <= B
  | [], _, _ => Nat.zero_le B
  | _ :: _, h, 0 => h _ (List.Mem.head _)
  | _ :: l, h, i + 1 => nth_le_of B l (fun x hx => h x (List.Mem.tail _ hx)) i

theorem predL_le (B : Nat) : forall (l : List Nat), (forall x, x ∈ l -> x <= B) -> forall x, x ∈ predL l -> x <= B
  | [], _, _, hx => nomatch hx
  | 0 :: l, h, x, hx => by
    cases hx with
    | head => exact Nat.zero_le B
    | tail _ hx' => exact predL_le B l (fun y hy => h y (List.Mem.tail _ hy)) x hx'
  | (w + 1) :: l, h, x, hx => by
    cases hx with
    | head => exact Nat.le_trans (Nat.le_succ w) (h (w + 1) (List.Mem.head _))
    | tail _ hx' => exact predL_le B l (fun y hy => h y (List.Mem.tail _ hy)) x hx'

theorem cone_nth (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j) (i : Nat) :
    nthN (predL (Found.Pnp1281.coneL pr J j)) i <= j :=
  nth_le_of j _ (predL_le j _ (cone_le pr J j hpr)) i

end Found.Pnp2075

#print axioms Found.Pnp2075.need_le
#print axioms Found.Pnp2075.cone_le
#print axioms Found.Pnp2075.nth_le_of
#print axioms Found.Pnp2075.predL_le
#print axioms Found.Pnp2075.cone_nth
