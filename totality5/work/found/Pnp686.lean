/-
  T330 piece 686. found/Pnp686 -- binary labels of node numbers (route (a)-2, step (v): Valiant's
  depth reduction applied to the PPST block graph, whose edges go from earlier to later blocks).

  bin l n writes n < 2^l with l bits, most significant first (len_bin, val_bin). For numbers below
  2^l, i < j gives bin l i < bin l j lexicographically (bin_lt). So any graph on the nodes
  0, ..., 2^l - 1 whose edges go from smaller to larger numbers is labelled as Pnp680.Inc requires,
  and the depth reduction (Pnp684.short_paths) applies to the block graph directly.
    * sb, bin; e11, lt_cancel_l, sub_add', lt_sub, len_bin, val_bin, lt_two, bin_lt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp676
import found.Pnp677
import lib.Semi

namespace Found.Pnp686

open Found.Pnp675 (ltL)
open Found.Pnp676 (p2 val val_lt)

/-- n - a, by structural recursion. -/
def sb : Nat -> Nat -> Nat
  | 0, n => n
  | _ + 1, 0 => 0
  | a + 1, n + 1 => sb a n

/-- n in l bits, most significant first (n taken below 2^l). -/
def bin : Nat -> Nat -> List Bool
  | 0, _ => []
  | l + 1, n => match Nat.ble (p2 l) n with
    | true => true :: bin l (sb (p2 l) n)
    | false => false :: bin l n

theorem len_bin : forall (l n : Nat), (bin l n).length = l
  | 0, _ => rfl
  | l + 1, n => by
    show (match Nat.ble (p2 l) n with
      | true => true :: bin l (sb (p2 l) n)
      | false => false :: bin l n).length = l + 1
    cases Nat.ble (p2 l) n with
    | true => exact congrArg Nat.succ (len_bin l _)
    | false => exact congrArg Nat.succ (len_bin l n)

theorem e11 (a b : Nat) : a + 1 + b = a + b + 1 := by lib_nat

theorem lt_cancel_l : forall (a b c : Nat), a + b < a + c -> b < c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [e11, e11] at h
    exact lt_cancel_l a b c (Nat.lt_of_succ_lt_succ h)

theorem sub_add' : forall (a n : Nat), a <= n -> a + sb a n = n
  | 0, n, _ => Nat.zero_add n
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, n + 1, h => by
    show a + 1 + sb a n = n + 1
    rw [Nat.add_assoc, Nat.add_comm 1, <- Nat.add_assoc, sub_add' a n (Nat.le_of_succ_le_succ h)]

theorem lt_sub (a n b : Nat) (ha : a <= n) (h : n < a + b) : sb a n < b := by
  have q := sub_add' a n ha
  rw [<- q] at h
  exact lt_cancel_l a _ b h

/-- The value of bin l n is n, for n below 2^l. -/
theorem val_bin : forall (l n : Nat), n < p2 l -> val (bin l n) = n
  | 0, n, h => by
    cases n with
    | zero => rfl
    | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)
  | l + 1, n, h => by
    show val (match Nat.ble (p2 l) n with
      | true => true :: bin l (sb (p2 l) n)
      | false => false :: bin l n) = n
    cases e : Nat.ble (p2 l) n with
    | true =>
      have ha : p2 l <= n := Found.Pnp677.ble_le _ _ e
      show p2 (bin l (sb (p2 l) n)).length + val (bin l (sb (p2 l) n)) = n
      rw [len_bin, val_bin l (sb (p2 l) n) (lt_sub (p2 l) n (p2 l) ha h)]
      exact sub_add' _ _ ha
    | false =>
      have hb : n < p2 l := Found.Pnp677.ble_lt (p2 l) n e
      exact val_bin l n hb

/-- Two different values on lists of one length: the order of the values is the lexicographic order. -/
theorem lt_two : forall (u v : List Bool), u.length = v.length -> val u < val v -> ltL u v
  | [], [], _, h => absurd h (Nat.lt_irrefl 0)
  | [], _ :: _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | false :: u, true :: v, _, _ => True.intro
  | true :: u, false :: v, hl, h => by
    have e : u.length = v.length := Nat.succ.inj hl
    have q : p2 u.length + val u < val v := h
    have r := val_lt v
    rw [<- e] at r
    exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) q) r) (Nat.lt_irrefl _)
  | false :: u, false :: v, hl, h => lt_two u v (Nat.succ.inj hl) h
  | true :: u, true :: v, hl, h => by
    have e : u.length = v.length := Nat.succ.inj hl
    have q : p2 u.length + val u < p2 v.length + val v := h
    rw [e] at q
    exact lt_two u v e (lt_cancel_l _ _ _ q)

/-- Smaller numbers have lexicographically smaller labels. -/
theorem bin_lt (l i j : Nat) (hi : i < p2 l) (hj : j < p2 l) (h : i < j) : ltL (bin l i) (bin l j) := by
  apply lt_two (bin l i) (bin l j) ((len_bin l i).trans (len_bin l j).symm)
  rw [val_bin l i hi, val_bin l j hj]
  exact h

end Found.Pnp686

#print axioms Found.Pnp686.len_bin
#print axioms Found.Pnp686.e11
#print axioms Found.Pnp686.lt_cancel_l
#print axioms Found.Pnp686.sub_add'
#print axioms Found.Pnp686.lt_sub
#print axioms Found.Pnp686.val_bin
#print axioms Found.Pnp686.lt_two
#print axioms Found.Pnp686.bin_lt
