/-
  T330 piece 2310. found/Pnp2310 -- a strictly sorted list is fixed by its counts (cell 3, (S1') (ii): the sorted
  list of events is unique).

  cnt a l counts the occurrences of a in l, and srt l says that l strictly increases. Two strictly increasing lists
  with the same counts are equal (srt_unique). So a verifier that receives a list S of event keys only has to check
  that S strictly increases (a neighbour check) and that S has the counts of the time-ordered list of keys; then S
  is the sorted list. The counts check is what a permutation network certifies.
    * ltb, ltb_lt, lt_ltb, cnt, srt, srt_tail, cnt_below, add_cancel_left, srt_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2300

namespace Found.Pnp2310

set_option autoImplicit false

open Found.Pnp2300 (beq_eq)

def ltb : Nat -> Nat -> Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltb a b

theorem ltb_lt : forall a b : Nat, ltb a b = true -> a < b
  | 0, 0, h => by cases h
  | _ + 1, 0, h => by cases h
  | 0, b + 1, _ => Nat.succ_pos b
  | a + 1, b + 1, h => Nat.succ_lt_succ (ltb_lt a b h)

theorem lt_ltb : forall a b : Nat, a < b -> ltb a b = true
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => lt_ltb a b (Nat.lt_of_succ_lt_succ h)

def cnt (a : Nat) : List Nat -> Nat
  | [] => 0
  | b :: l => (match Nat.beq a b with | true => 1 | false => 0) + cnt a l

def srt : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: l => ltb a b && srt (b :: l)

theorem srt_tail (a : Nat) (l : List Nat) (h : srt (a :: l) = true) : srt l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h' : (ltb a b && srt (b :: l)) = true := h
    cases hb : ltb a b with
    | true => rw [hb] at h'; exact h'
    | false => rw [hb] at h'; cases h'

theorem beq_lt (a b : Nat) (h : a < b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => rw [beq_eq a b hb] at h; exact absurd h (Nat.lt_irrefl b)

/-- Nothing below the head of a strictly increasing list occurs in it. -/
theorem cnt_below (a : Nat) : forall (l : List Nat) (b : Nat), srt (b :: l) = true -> a < b -> cnt a (b :: l) = 0
  | [], b, _, hab => by
    show (match Nat.beq a b with | true => 1 | false => 0) + 0 = 0
    rw [beq_lt a b hab]
  | c :: l, b, h, hab => by
    have h' : (ltb b c && srt (c :: l)) = true := h
    have hbc : ltb b c = true := by
      cases hq : ltb b c with
      | true => rfl
      | false => rw [hq] at h'; cases h'
    rw [hbc] at h'
    have ih := cnt_below a l c h' (Nat.lt_trans hab (ltb_lt b c hbc))
    show (match Nat.beq a b with | true => 1 | false => 0) + cnt a (c :: l) = 0
    rw [beq_lt a b hab, ih]

theorem add_cancel_left : forall (k m n : Nat), k + m = k + n -> m = n
  | 0, m, n, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, m, n, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_cancel_left k m n (Nat.succ.inj h)

theorem head_pos (a : Nat) (l : List Nat) : 0 < cnt a (a :: l) := by
  show 0 < (match Nat.beq a a with | true => 1 | false => 0) + cnt a l
  rw [Found.Pnp2281.beq_self a, Nat.add_comm]
  exact Nat.succ_pos _

/-- Two strictly increasing lists with the same counts are equal. -/
theorem srt_unique : forall (l1 l2 : List Nat), srt l1 = true -> srt l2 = true ->
    (forall a, cnt a l1 = cnt a l2) -> l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: l2, _, _, hc => by
    have e := hc b
    have p := head_pos b l2
    rw [<- e] at p
    exact absurd p (Nat.lt_irrefl 0)
  | a :: l1, [], _, _, hc => by
    have e := hc a
    have p := head_pos a l1
    rw [e] at p
    exact absurd p (Nat.lt_irrefl 0)
  | a :: l1, b :: l2, h1, h2, hc => by
    have hab : a = b := by
      cases Nat.lt_or_ge a b with
      | inl hl =>
        have e := hc a
        rw [cnt_below a l2 b h2 hl] at e
        have p := head_pos a l1
        rw [e] at p
        exact absurd p (Nat.lt_irrefl 0)
      | inr hg =>
        cases Nat.lt_or_ge b a with
        | inl hl =>
          have e := hc b
          rw [cnt_below b l1 a h1 hl] at e
          have p := head_pos b l2
          rw [<- e] at p
          exact absurd p (Nat.lt_irrefl 0)
        | inr hg2 => exact Nat.le_antisymm hg2 hg
    subst hab
    have ht : forall x, cnt x l1 = cnt x l2 := fun x =>
      add_cancel_left (match Nat.beq x a with | true => 1 | false => 0) _ _ (hc x)
    rw [srt_unique l1 l2 (srt_tail a l1 h1) (srt_tail a l2 h2) ht]

end Found.Pnp2310
#print axioms Found.Pnp2310.ltb
#print axioms Found.Pnp2310.ltb_lt
#print axioms Found.Pnp2310.lt_ltb
#print axioms Found.Pnp2310.cnt
#print axioms Found.Pnp2310.srt
#print axioms Found.Pnp2310.srt_tail
#print axioms Found.Pnp2310.beq_lt
#print axioms Found.Pnp2310.cnt_below
#print axioms Found.Pnp2310.add_cancel_left
#print axioms Found.Pnp2310.head_pos
#print axioms Found.Pnp2310.srt_unique
