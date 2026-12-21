/-
  T330 piece 2323. found/Pnp2323 -- the sorting network yields the unique strictly increasing list (cell 3, local
  check of a run record).

  A sorted list (Pnp2315 sortedB) in which every value occurs at most once is strictly increasing (strict_of). So for
  a list of length 2^k with distinct entries, the Batcher network srtB k gives exactly the strictly increasing list
  with the same entries (sort_eq: by srtB_sorted, cnt_srtB and srt_unique). Event keys are numbers kb (kb r l) t with
  level and time below a bound B (kb a t = a B + t); the lexicographic order of (register, level, time) is the order of
  the keys (kb_hi, kb_lo), so a record sorted by the network is grouped by register and level and ordered by time.
    * cnt_tail, strict_of, sort_eq, kb, kb_hi, kb_lo, key_hi, key_mid, key_lo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2315
import found.Pnp2303

namespace Found.Pnp2323

set_option autoImplicit false

open Found.Pnp2281 (beq_self)
open Found.Pnp2303 (and_true_iff)
open Found.Pnp2310 (ltb lt_ltb cnt srt srt_unique)
open Found.Pnp2311 (srtB cnt_srtB)
open Found.Pnp2315 (sortedB srtB_sorted)

theorem cnt_tail (x a : Nat) (l : List Nat) : cnt x l <= cnt x (a :: l) := Nat.le_add_left _ _

theorem strict_of : forall l : List Nat, sortedB l = true -> (forall a, cnt a l <= 1) -> srt l = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: t, hs, hc => by
    have h1 := (and_true_iff _ _).mp hs
    have hab : a < b := by
      cases Nat.lt_or_ge a b with
      | inl h => exact h
      | inr h =>
        cases Nat.lt_or_ge b a with
        | inl h' =>
          have e : (!(ltb b a)) = true := h1.1
          rw [lt_ltb b a h'] at e
          cases e
        | inr h' =>
          have e : a = b := Nat.le_antisymm h' h
          have c2 := hc a
          rw [<- e] at c2
          have e2 : cnt a (a :: a :: t) = 1 + (1 + cnt a t) := by
            show (match Nat.beq a a with | true => 1 | false => 0) +
              ((match Nat.beq a a with | true => 1 | false => 0) + cnt a t) = _
            rw [beq_self]
          rw [e2] at c2
          exact absurd c2 (Nat.not_le_of_gt
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.add_le_add_left (Nat.le_add_right 1 _) 1)))
    show (ltb a b && srt (b :: t)) = true
    rw [lt_ltb a b hab]
    exact strict_of (b :: t) h1.2 (fun x => Nat.le_trans (cnt_tail x a (b :: t)) (hc x))

/-- On a list of length 2^k with distinct entries the sorting network gives the strictly increasing list with the
    same entries. -/
theorem sort_eq (k : Nat) (l m : List Nat) (hl : l.length = 2 ^ k) (hd : forall a, cnt a l <= 1)
    (hm : srt m = true) (hc : forall a, cnt a m = cnt a l) : srtB k l = m :=
  srt_unique (srtB k l) m
    (strict_of _ (srtB_sorted k l hl) (fun a => by rw [cnt_srtB]; exact hd a)) hm
    (fun a => by rw [cnt_srtB, hc a])

def kb (B a t : Nat) : Nat := a * B + t

theorem kb_hi (B a a' t t' : Nat) (ha : a < a') (ht : t < B) : kb B a t < kb B a' t' := by
  show a * B + t < a' * B + t'
  have h1 : a * B + t < (a + 1) * B := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left ht _
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right B ha) (Nat.le_add_right _ _))

theorem kb_lo (B a t t' : Nat) (ht : t < t') : kb B a t < kb B a t' := Nat.add_lt_add_left ht _

theorem key_hi (B r r' l l' t t' : Nat) (hr : r < r') (hl : l < B) (ht : t < B) :
    kb B (kb B r l) t < kb B (kb B r' l') t' :=
  kb_hi B _ _ t t' (kb_hi B r r' l l' hr hl) ht

theorem key_mid (B r l l' t t' : Nat) (hl : l < l') (ht : t < B) :
    kb B (kb B r l) t < kb B (kb B r l') t' :=
  kb_hi B _ _ t t' (kb_lo B r l l' hl) ht

theorem key_lo (B r l t t' : Nat) (ht : t < t') : kb B (kb B r l) t < kb B (kb B r l) t' := kb_lo B _ t t' ht

end Found.Pnp2323
#print axioms Found.Pnp2323.cnt_tail
#print axioms Found.Pnp2323.strict_of
#print axioms Found.Pnp2323.sort_eq
#print axioms Found.Pnp2323.kb
#print axioms Found.Pnp2323.kb_hi
#print axioms Found.Pnp2323.kb_lo
#print axioms Found.Pnp2323.key_hi
#print axioms Found.Pnp2323.key_mid
#print axioms Found.Pnp2323.key_lo
