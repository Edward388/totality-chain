/-
  ns/Kuhn12.lean — T37 goal NS-CN1c-3 (fixed points of the switch): for a door of a simplex whose labels are at most
  n, the switch sw keeps the door exactly when the erased vertex carries the label n — then the labels of the
  simplex are 0, …, n, each once (a fully labelled simplex).
    idx_len        the index list of the value v has cnt v entries
    cntLt, cntLt_le, cntLt_succ, cntLt_door     counting the entries below n
    door_no_n      a door facet (each k < n once, n entries) has no entry n
    other_ne       label < n  ⇒  findOther l i ≠ i
    other_eq_n     label = n  ⇒  findOther l i = i
    sw_fix_iff     findOther l i = i  ↔  atN l i = n          (labels ≤ n)
  Lean 4 core plus ns/Kuhn5. Proofs by hand.
-/
import ns.Kuhn5

namespace Kuhn12
open Kuhn3 Kuhn4 Kuhn5

theorem idx_len (v : Nat) : ∀ (l : List Nat) (k : Nat), (idxA v l k).length = cnt v l
  | [], _ => rfl
  | x :: xs, k => by
    show (match Nat.beq x v with
      | true => k :: idxA v xs (k + 1)
      | false => idxA v xs (k + 1)).length = cnt v (x :: xs)
    cases hb : Nat.beq x v with
    | true =>
      rw [cnt_cons_t v x xs hb]
      exact congrArg Nat.succ (idx_len v xs (k + 1))
    | false =>
      rw [cnt_cons_f v x xs hb]
      exact idx_len v xs (k + 1)

/-- Number of entries below n. -/
def cntLt (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    match Nat.blt x n with
    | true => cntLt n xs + 1
    | false => cntLt n xs

theorem cntLt_le (n : Nat) : ∀ l : List Nat, cntLt n l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    show (match Nat.blt x n with
      | true => cntLt n xs + 1
      | false => cntLt n xs) ≤ xs.length + 1
    cases Nat.blt x n with
    | true => exact Nat.succ_le_succ (cntLt_le n xs)
    | false => exact Nat.le_succ_of_le (cntLt_le n xs)

theorem ble_split : ∀ x n : Nat, Nat.ble x n = (Nat.blt x n || Nat.beq x n)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | x + 1, n + 1 => ble_split x n

theorem blt_zero : ∀ x : Nat, Nat.blt x 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem cntLt_zero : ∀ l : List Nat, cntLt 0 l = 0
  | [] => rfl
  | x :: xs => by
    show (match Nat.blt x 0 with
      | true => cntLt 0 xs + 1
      | false => cntLt 0 xs) = 0
    rw [blt_zero x]
    exact cntLt_zero xs

theorem cntLt_succ (n : Nat) : ∀ l : List Nat, cntLt (n + 1) l = cntLt n l + cnt n l
  | [] => rfl
  | x :: xs => by
    have ih := cntLt_succ n xs
    have hs : Nat.blt x (n + 1) = (Nat.blt x n || Nat.beq x n) := ble_split x n
    show (match Nat.blt x (n + 1) with
      | true => cntLt (n + 1) xs + 1
      | false => cntLt (n + 1) xs)
      = (match Nat.blt x n with
      | true => cntLt n xs + 1
      | false => cntLt n xs) + cnt n (x :: xs)
    rw [hs]
    cases h1 : Nat.blt x n with
    | true =>
      cases h2 : Nat.beq x n with
      | true =>
        rw [cnt_cons_t n x xs h2]
        exact absurd (eq_of_beq x n h2) (fun e => by rw [e] at h1; exact Bool.noConfusion ((blt_self n).symm.trans h1))
      | false =>
        rw [cnt_cons_f n x xs h2, ih]
        exact (add_succ_comm _ _).symm
    | false =>
      cases h2 : Nat.beq x n with
      | true =>
        rw [cnt_cons_t n x xs h2, ih]
        rfl
      | false =>
        rw [cnt_cons_f n x xs h2, ih]
        rfl
where
  blt_self : ∀ n : Nat, Nat.blt n n = false
    | 0 => rfl
    | n + 1 => blt_self n

/-- With each k < m counted once, m entries lie below m. -/
theorem cntLt_door (L : List Nat) : ∀ m : Nat, (∀ k, k < m → cnt k L = 1) → cntLt m L = m
  | 0, _ => cntLt_zero L
  | m + 1, h => by
    rw [cntLt_succ m L, cntLt_door L m (fun k hk => h k (Nat.le_succ_of_le hk)), h m (Nat.le_refl _)]

theorem add_le_self : ∀ n c : Nat, n + c ≤ n → c = 0
  | 0, 0, _ => rfl
  | 0, c + 1, h => absurd h (Nat.not_succ_le_zero (0 + c))
  | n + 1, c, h => by
    rw [add_succ_comm] at h
    exact add_le_self n c (Nat.le_of_succ_le_succ h)

/-- **A door facet has no entry n.** -/
theorem door_no_n (n : Nat) (L : List Nat) (hl : L.length = n) (h : ∀ k, k < n → cnt k L = 1) : cnt n L = 0 := by
  have a := cntLt_le (n + 1) L
  rw [cntLt_succ n L, cntLt_door L n h, hl] at a
  exact add_le_self n _ a

theorem len_erase : ∀ (l : List Nat) (i : Nat), i < l.length → (eraseN l i).length + 1 = l.length
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => congrArg Nat.succ (len_erase xs i (Nat.le_of_succ_le_succ h))

theorem cnt_at (l : List Nat) (i : Nat) (hi : i < l.length) :
    cnt (atN l i) l = cnt (atN l i) (eraseN l i) + 1 := by
  rw [← cnt_erase (atN l i) l i hi, beq_self]
  rfl

theorem other_key (l : List Nat) (i : Nat) : ∀ L : List Nat, idxA (atN l i) l 0 = L → L.length = 2 → i ∈ L →
    findOther l i ≠ i
  | [], _, c, _ => Nat.noConfusion c
  | [_], _, c, _ => Nat.noConfusion (Nat.succ.inj c)
  | _ :: _ :: _ :: _, _, c, _ => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj c))
  | [p, q], hL, _, hm => by
    have hpq : p < q := idx_two (atN l i) l 0 p q hL
    unfold findOther
    rw [hL]
    show (match Nat.beq i p with
      | true => q
      | false => p) ≠ i
    cases hb : Nat.beq i p with
    | true =>
      have e := eq_of_beq i p hb
      rw [e]
      exact ne_of_lt' hpq
    | false =>
      cases mem_two hm with
      | inl e =>
        rw [e, beq_self] at hb
        exact Bool.noConfusion hb
      | inr e =>
        rw [e]
        intro e2
        have e3 : p = q := e2
        rw [e3] at hpq
        exact Nat.lt_irrefl q hpq

theorem one_key (l : List Nat) (i : Nat) : ∀ L : List Nat, idxA (atN l i) l 0 = L → L.length = 1 →
    findOther l i = i
  | [], _, c => Nat.noConfusion c
  | _ :: _ :: _, _, c => Nat.noConfusion (Nat.succ.inj c)
  | [p], hL, _ => by
    unfold findOther
    rw [hL]
    try rfl

/-- **Label below n: the switch moves.** -/
theorem other_ne (n : Nat) (l : List Nat) (i : Nat) (hi : i < l.length) (hd : Door n l i) (hlt : atN l i < n) :
    findOther l i ≠ i := by
  have c2 : (idxA (atN l i) l 0).length = 2 := by
    rw [idx_len, cnt_at l i hi, hd (atN l i) hlt]
  have hm : i ∈ idxA (atN l i) l 0 := by
    have m := idx_mem l 0 i hi
    rw [Nat.zero_add] at m
    exact m
  exact other_key l i (idxA (atN l i) l 0) rfl c2 hm

/-- **Label n: the switch stays.** -/
theorem other_eq_n (n : Nat) (l : List Nat) (i : Nat) (hi : i < l.length) (hl : l.length = n + 1) (hd : Door n l i)
    (he : atN l i = n) : findOther l i = i := by
  have el : (eraseN l i).length = n := Nat.succ.inj ((len_erase l i hi).trans hl)
  have z : cnt n (eraseN l i) = 0 := door_no_n n (eraseN l i) el hd
  have c1 : (idxA (atN l i) l 0).length = 1 := by
    rw [idx_len, cnt_at l i hi, he, z]
  exact one_key l i (idxA (atN l i) l 0) rfl c1

/-- **Fixed points of the switch** (labels at most n). -/
theorem sw_fix_iff (n : Nat) (l : List Nat) (i : Nat) (hi : i < l.length) (hl : l.length = n + 1) (hd : Door n l i)
    (hle : atN l i ≤ n) : findOther l i = i ↔ atN l i = n := by
  constructor
  · intro hf
    cases Nat.lt_or_ge (atN l i) n with
    | inl h => exact absurd hf (other_ne n l i hi hd h)
    | inr h => exact Nat.le_antisymm hle h
  · exact other_eq_n n l i hi hl hd

end Kuhn12

#print axioms Kuhn12.idx_len
#print axioms Kuhn12.cntLt_le
#print axioms Kuhn12.ble_split
#print axioms Kuhn12.cntLt_succ
#print axioms Kuhn12.cntLt_door
#print axioms Kuhn12.add_le_self
#print axioms Kuhn12.door_no_n
#print axioms Kuhn12.len_erase
#print axioms Kuhn12.cnt_at
#print axioms Kuhn12.other_key
#print axioms Kuhn12.one_key
#print axioms Kuhn12.other_ne
#print axioms Kuhn12.other_eq_n
#print axioms Kuhn12.sw_fix_iff
