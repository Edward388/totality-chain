/-
  T330 piece 2314. found/Pnp2314 -- Batcher's sort sorts every 0-1 list (cell 3, (S1') (ii)).

  b01 l says every entry of l is 0 or 1. For such a list, the number of zeros plus the number of ones is its length
  (cnt01). Halving a list of length n + m gives parts of lengths n and m (len_take, len_drop) that are still 0-1
  lists. So by induction on k, with Pnp2313.mrg_blk for the merge, srtB k l = blk (cnt 0 l) (cnt 1 l) for every
  0-1 list of length 2^k (srtB_01).
    * b01, cnt01, b01_take, b01_drop, len_td, srtB_01.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2313

namespace Found.Pnp2314

set_option autoImplicit false

open Found.Pnp2310 (cnt)
open Found.Pnp2311 (takeN dropN srtB cnt_td)
open Found.Pnp2313 (blk mrg_blk pow_two)

def b01 : List Nat -> Bool
  | [] => true
  | 0 :: l => b01 l
  | 1 :: l => b01 l
  | (_ + 2) :: _ => false

theorem cnt01 : forall l : List Nat, b01 l = true -> cnt 0 l + cnt 1 l = l.length
  | [], _ => rfl
  | 0 :: l, h => by
    show (1 + cnt 0 l) + (0 + cnt 1 l) = l.length + 1
    rw [Nat.zero_add, Nat.add_assoc, cnt01 l h, Nat.add_comm]
  | 1 :: l, h => by
    show (0 + cnt 0 l) + (1 + cnt 1 l) = l.length + 1
    rw [Nat.zero_add, Nat.add_comm 1, <- Nat.add_assoc, cnt01 l h]
  | (_ + 2) :: _, h => by cases h

theorem b01_take : forall (n : Nat) (l : List Nat), b01 l = true -> b01 (takeN n l) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, 0 :: l, h => b01_take n l h
  | n + 1, 1 :: l, h => b01_take n l h
  | _ + 1, (_ + 2) :: _, h => by cases h

theorem b01_drop : forall (n : Nat) (l : List Nat), b01 l = true -> b01 (dropN n l) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | n + 1, 0 :: l, h => b01_drop n l h
  | n + 1, 1 :: l, h => b01_drop n l h
  | _ + 1, (_ + 2) :: _, h => by cases h

theorem len_td : forall (n m : Nat) (l : List Nat), l.length = n + m ->
    (takeN n l).length = n /\ (dropN n l).length = m
  | 0, m, l, h => And.intro rfl (by rw [Nat.zero_add] at h; exact h)
  | n + 1, m, [], h => by
    rw [Nat.succ_add] at h
    cases h
  | n + 1, m, _ :: l, h => by
    rw [Nat.succ_add] at h
    have ih := len_td n m l (Nat.succ.inj h)
    exact And.intro (congrArg Nat.succ ih.1) ih.2

theorem srtB_01 : forall (k : Nat) (l : List Nat), b01 l = true -> l.length = 2 ^ k ->
    srtB k l = blk (cnt 0 l) (cnt 1 l)
  | 0, l, hb, hl => by
    cases l with
    | nil => exact Nat.noConfusion (hl : 0 = 0 + 1)
    | cons x t =>
      cases t with
      | cons _ t2 => exact Nat.noConfusion (Nat.succ.inj (hl : t2.length + 1 + 1 = 0 + 1))
      | nil =>
        cases x with
        | zero => rfl
        | succ x =>
          cases x with
          | zero => rfl
          | succ _ => cases hb
  | k + 1, l, hb, hl => by
    rw [pow_two] at hl
    have ⟨ht, hd⟩ := len_td (2 ^ k) (2 ^ k) l hl
    have bt := b01_take (2 ^ k) l hb
    have bd := b01_drop (2 ^ k) l hb
    show Found.Pnp2311.mrg k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l)) = _
    rw [srtB_01 k _ bt ht, srtB_01 k _ bd hd,
      mrg_blk k _ _ _ _ ((cnt01 _ bt).trans ht) ((cnt01 _ bd).trans hd), cnt_td, cnt_td]

end Found.Pnp2314
#print axioms Found.Pnp2314.b01
#print axioms Found.Pnp2314.cnt01
#print axioms Found.Pnp2314.b01_take
#print axioms Found.Pnp2314.b01_drop
#print axioms Found.Pnp2314.len_td
#print axioms Found.Pnp2314.srtB_01
