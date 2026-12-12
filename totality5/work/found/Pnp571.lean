/-
  T330 piece 571. found/Pnp571 -- a longest branch of a decision tree (route W, algorithmic side:
  first piece of the IMP-style tree that queries all variables of a long canonical branch).

  lpath T follows, at every node, a child of largest height; it is a root-to-leaf path of T
  (lpath_follows) of length ht T (lpath_len). In the tree of Impagliazzo, Matthews and Paturi
  (2012, Lemma 3.3) the variables of this branch of the canonical tree of the first tall DNF are
  queried in full, so every DNF that is worked on adds more than k queries to every path.
    * lpath; ble_false, mx_l, mx_r, lpath_len, lpath_follows.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp551

namespace Found.Pnp571

open Found.Pnp339 (DT)
open Found.Pnp341 (Follows)
open Found.Pnp422 (ht mx)

/-- A longest branch: at every node a child of largest height. -/
def lpath : DT -> List (Nat × Bool)
  | .leaf _ => []
  | .node v l r => match Nat.ble (ht r) (ht l) with
    | true => (v, false) :: lpath l
    | false => (v, true) :: lpath r

theorem ble_false : forall a b : Nat, Nat.ble a b = false -> b <= a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_le _
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false a b h)

theorem mx_l : forall a b : Nat, b <= a -> mx a b = a
  | 0, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => congrArg (fun x => x + 1) (mx_l a b (Nat.le_of_succ_le_succ h))

theorem mx_r : forall a b : Nat, a <= b -> mx a b = b
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => congrArg (fun x => x + 1) (mx_r a b (Nat.le_of_succ_le_succ h))

theorem lpath_len : forall T : DT, (lpath T).length = ht T
  | .leaf _ => rfl
  | .node v l r => by
    show (match Nat.ble (ht r) (ht l) with
      | true => (v, false) :: lpath l
      | false => (v, true) :: lpath r).length = mx (ht l) (ht r) + 1
    cases hb : Nat.ble (ht r) (ht l) with
    | true =>
      show (lpath l).length + 1 = mx (ht l) (ht r) + 1
      rw [lpath_len l, mx_l (ht l) (ht r) (Found.Pnp551.ble_le _ _ hb)]
    | false =>
      show (lpath r).length + 1 = mx (ht l) (ht r) + 1
      rw [lpath_len r, mx_r (ht l) (ht r) (ble_false _ _ hb)]

theorem lpath_follows : forall T : DT, Exists fun c => Follows (lpath T) T (.leaf c)
  | .leaf c => ⟨c, rfl⟩
  | .node v l r => by
    cases hb : Nat.ble (ht r) (ht l) with
    | true =>
      obtain ⟨c, hc⟩ := lpath_follows l
      refine ⟨c, ?_⟩
      show Follows (match Nat.ble (ht r) (ht l) with
        | true => (v, false) :: lpath l
        | false => (v, true) :: lpath r) (.node v l r) (.leaf c)
      rw [hb]
      exact ⟨rfl, hc⟩
    | false =>
      obtain ⟨c, hc⟩ := lpath_follows r
      refine ⟨c, ?_⟩
      show Follows (match Nat.ble (ht r) (ht l) with
        | true => (v, false) :: lpath l
        | false => (v, true) :: lpath r) (.node v l r) (.leaf c)
      rw [hb]
      exact ⟨rfl, hc⟩

end Found.Pnp571

#print axioms Found.Pnp571.ble_false
#print axioms Found.Pnp571.mx_l
#print axioms Found.Pnp571.mx_r
#print axioms Found.Pnp571.lpath_len
#print axioms Found.Pnp571.lpath_follows
