/-
  T330 piece 1722. found/Pnp1722 -- the honest item list (route (a)-2, PNP_MAP note 91 progress 371,
  completeness step H6v-2): the items of the honest string are the field lists F v of the nodes v of a
  list l, one after another (cc F l). Every node of l splits l as l1 ++ v :: l2 (mem_split), and then
  the item list is cc F l1 ++ (F v ++ cc F l2) (cc_app), so item v sits after |l1| items; when every
  item has L fields, the fields before it number |l1| L (len_cc), and all fields have width W when every
  item's do (allW_cc).

  cc, mem_split, cc_app, len_cc, allW_cc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1679
import found.Pnp1674

namespace Found.Pnp1722

set_option autoImplicit false

open Found.Pnp1653 (AllW)
open Found.Pnp1679 (MemN)

/-- The items of the nodes of l, one after another. -/
def cc (F : Nat -> List (List Bool)) : List Nat -> List (List Bool)
  | [] => []
  | v :: l => F v ++ cc F l

theorem app_assoc' : forall (a b c : List (List Bool)), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem mem_split (v : Nat) : forall l : List Nat, MemN v l ->
    Exists fun l1 : List Nat => Exists fun l2 : List Nat => l = l1 ++ v :: l2
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | inl e => exact ⟨[], l, by rw [e]; rfl⟩
    | inr h' =>
      obtain ⟨l1, l2, e⟩ := mem_split v l h'
      exact ⟨x :: l1, l2, by rw [e]; rfl⟩

theorem cc_app (F : Nat -> List (List Bool)) (v : Nat) (l2 : List Nat) :
    forall l1 : List Nat, cc F (l1 ++ v :: l2) = cc F l1 ++ (F v ++ cc F l2)
  | [] => rfl
  | x :: l1 => by
    show F x ++ cc F (l1 ++ v :: l2) = (F x ++ cc F l1) ++ (F v ++ cc F l2)
    rw [cc_app F v l2 l1, app_assoc']

theorem len_cc (F : Nat -> List (List Bool)) (L : Nat) (h : forall v, (F v).length = L) :
    forall l : List Nat, (cc F l).length = l.length * L
  | [] => (Nat.zero_mul L).symm
  | v :: l => by
    show (F v ++ cc F l).length = (l.length + 1) * L
    rw [Found.Pnp1674.len_appL, h v, len_cc F L h l, Nat.succ_mul, Nat.add_comm]

theorem allW_cc (F : Nat -> List (List Bool)) (W : Nat) (h : forall v, AllW W (F v)) :
    forall l : List Nat, AllW W (cc F l)
  | [] => trivial
  | v :: l => Found.Pnp1674.allW_app W _ _ (h v) (allW_cc F W h l)

end Found.Pnp1722

#print axioms Found.Pnp1722.app_assoc'
#print axioms Found.Pnp1722.mem_split
#print axioms Found.Pnp1722.cc_app
#print axioms Found.Pnp1722.len_cc
#print axioms Found.Pnp1722.allW_cc
