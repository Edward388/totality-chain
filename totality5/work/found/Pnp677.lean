/-
  T330 piece 677. found/Pnp677 -- the class of an edge as a computed index, and a smallest class
  (route (a)-2, step (v-b): Valiant's depth reduction, choosing the class of edges to remove).

  fdN u v computes the first position where u and v differ; it is the class FD of Pnp675
  (fdN_of_FD), so the class of an edge is unique (fd_unique). For any l >= 1 numbers f 0, ..., f (l-1)
  some index m < l has l * f m <= f 0 + ... + f (l-1) (min_avg, through the smallest entry argm):
  the smallest edge class has at most a 1/l share of the edges.
    * fdN, sumF, argm; fdN_of_FD, fd_unique, ble_le, ble_lt, beq_eq, argm_lt, argm_min, sum_ge, min_avg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp675

namespace Found.Pnp677

open Found.Pnp675 (FD)

/-- The first position where two lists differ. -/
def fdN : List Bool -> List Bool -> Option Nat
  | [], _ => none
  | _ :: _, [] => none
  | false :: u, false :: v => (fdN u v).map Nat.succ
  | true :: u, true :: v => (fdN u v).map Nat.succ
  | false :: _, true :: _ => some 0
  | true :: _, false :: _ => some 0

theorem fdN_of_FD : forall (u v : List Bool) (j : Nat), FD u v j -> fdN u v = some j
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | false :: _, false :: _, 0, h => absurd rfl h
  | true :: _, true :: _, 0, h => absurd rfl h
  | false :: _, true :: _, 0, _ => rfl
  | true :: _, false :: _, 0, _ => rfl
  | false :: u, false :: v, j + 1, h => by
    show (fdN u v).map Nat.succ = some (j + 1)
    rw [fdN_of_FD u v j h.2]; rfl
  | true :: u, true :: v, j + 1, h => by
    show (fdN u v).map Nat.succ = some (j + 1)
    rw [fdN_of_FD u v j h.2]; rfl
  | false :: _, true :: _, _ + 1, h => Bool.noConfusion h.1
  | true :: _, false :: _, _ + 1, h => Bool.noConfusion h.1

theorem fd_unique (u v : List Bool) (i j : Nat) (hi : FD u v i) (hj : FD u v j) : i = j :=
  Option.some.inj ((fdN_of_FD u v i hi).symm.trans (fdN_of_FD u v j hj))

theorem ble_le : forall a b : Nat, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem ble_lt : forall a b : Nat, Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_lt a b h)

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

/-- f 0 + ... + f (l - 1). -/
def sumF (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | l + 1 => sumF f l + f l

/-- An index of a smallest entry among f 0, ..., f l. -/
def argm (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | l + 1 => match Nat.ble (f (argm f l)) (f (l + 1)) with
    | true => argm f l
    | false => l + 1

theorem argm_lt (f : Nat -> Nat) : forall l, argm f l < l + 1
  | 0 => Nat.zero_lt_one
  | l + 1 => by
    show (match Nat.ble (f (argm f l)) (f (l + 1)) with
      | true => argm f l
      | false => l + 1) < l + 1 + 1
    cases Nat.ble (f (argm f l)) (f (l + 1)) with
    | true => exact Nat.lt_succ_of_lt (argm_lt f l)
    | false => exact Nat.lt_succ_self _

theorem argm_min (f : Nat -> Nat) : forall l i, i < l + 1 -> f (argm f l) <= f i
  | 0, i, h => by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)
  | l + 1, i, h => by
    show f (match Nat.ble (f (argm f l)) (f (l + 1)) with
      | true => argm f l
      | false => l + 1) <= f i
    cases e : Nat.ble (f (argm f l)) (f (l + 1)) with
    | true =>
      cases Nat.lt_or_ge i (l + 1) with
      | inl hi => exact argm_min f l i hi
      | inr hi =>
        have hil : i = l + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) hi
        rw [hil]
        exact ble_le _ _ e
    | false =>
      have hlt : f (l + 1) <= f (argm f l) := Nat.le_of_lt (ble_lt _ _ e)
      cases Nat.lt_or_ge i (l + 1) with
      | inl hi => exact Nat.le_trans hlt (argm_min f l i hi)
      | inr hi =>
        have hil : i = l + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) hi
        rw [hil]
        exact Nat.le_refl _

theorem sum_ge (f : Nat -> Nat) (x : Nat) : forall l, (forall i, i < l -> x <= f i) -> l * x <= sumF f l
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | l + 1, h => by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (sum_ge f x l (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h l (Nat.lt_succ_self l))

/-- Some entry is at most the average. -/
theorem min_avg (f : Nat -> Nat) (l : Nat) :
    argm f l < l + 1 /\ (l + 1) * f (argm f l) <= sumF f (l + 1) :=
  And.intro (argm_lt f l) (sum_ge f _ (l + 1) (fun i hi => argm_min f l i hi))

end Found.Pnp677

#print axioms Found.Pnp677.fdN_of_FD
#print axioms Found.Pnp677.fd_unique
#print axioms Found.Pnp677.ble_le
#print axioms Found.Pnp677.ble_lt
#print axioms Found.Pnp677.beq_eq
#print axioms Found.Pnp677.argm_lt
#print axioms Found.Pnp677.argm_min
#print axioms Found.Pnp677.sum_ge
#print axioms Found.Pnp677.min_avg
