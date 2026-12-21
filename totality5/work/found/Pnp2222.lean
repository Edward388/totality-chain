/-
  T330 piece 2222. found/Pnp2222 -- reading a block of a table built block by block (gap reduction,
  window 5 side: the proof table of the machine tableau is laid out time by time and cell by cell, and
  its bit at position (i m + r) is bit r of block i, with no division).

  nth_app_l, nth_app_r: the bits of A ++ B. len_forR: forR n g has length n m when every block g i has
  length m. nth_forR: for i < n and r < m, the bit of forR n g at i m + r is the bit r of g i.
    * nth_app_l, nth_app_r, len_forR, pos_lt, nth_forR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2221
import found.Pnp9

namespace Found.Pnp2222

set_option autoImplicit false

open Found.Pnp9 (forR length_app)
open Found.Pnp2217 (nthB)

theorem nth_app_l (B : List Bool) : forall (A : List Bool) (i : Nat), i < A.length -> nthB (A ++ B) i = nthB A i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: A, i + 1, h => nth_app_l B A i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_r (B : List Bool) (i : Nat) : forall A : List Bool, nthB (A ++ B) (A.length + i) = nthB B i
  | [] => by
    show nthB B (0 + i) = nthB B i
    rw [Nat.zero_add]
  | a :: A => by
    show nthB (a :: (A ++ B)) (A.length + 1 + i) = nthB B i
    rw [Nat.succ_add]
    exact nth_app_r B i A

theorem len_forR (g : Nat -> List Bool) (m : Nat) (hg : forall i, (g i).length = m) :
    forall n, (forR n g).length = n * m
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
    show (forR n g ++ g n).length = (n + 1) * m
    rw [length_app, len_forR g m hg n, hg n, Nat.succ_mul]

theorem pos_lt (i n m r : Nat) (hi : i < n) (hr : r < m) : i * m + r < n * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (i * m))
    (by rw [<- Nat.succ_mul]; exact Nat.mul_le_mul_right m hi)

theorem nth_forR (g : Nat -> List Bool) (m : Nat) (hg : forall i, (g i).length = m) (r : Nat) (hr : r < m) :
    forall (n i : Nat), i < n -> nthB (forR n g) (i * m + r) = nthB (g i) r
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    show nthB (forR n g ++ g n) (i * m + r) = nthB (g i) r
    cases Nat.lt_or_ge i n with
    | inl hl =>
      rw [nth_app_l (g n) (forR n g) (i * m + r) (by rw [len_forR g m hg n]; exact pos_lt i n m r hl hr)]
      exact nth_forR g m hg r hr n i hl
    | inr hge =>
      have he : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [he, <- len_forR g m hg n]
      exact nth_app_r (g n) r (forR n g)

end Found.Pnp2222

#print axioms Found.Pnp2222.nth_app_l
#print axioms Found.Pnp2222.nth_app_r
#print axioms Found.Pnp2222.len_forR
#print axioms Found.Pnp2222.pos_lt
#print axioms Found.Pnp2222.nth_forR
