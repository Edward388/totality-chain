/-
  ns/Kuhn5.lean — T37 goal NS-CN1c-2 (second piece): doors and the door switch inside a simplex. For the label list
  l of a simplex, the facet opposite vertex i is a door when each label k < n occurs exactly once among the other
  vertices. The switch i ↦ findOther l i (hodge-free list combinatorics of ns/Kuhn4):
    cnt, eraseN, bit             label counts, the facet label list, indicator
    cnt_erase                    cnt k (l without entry i) + [l_i = k] = cnt k l
    add_rcancel                  a + c = b + c ⇒ a = b    (by hand, no propext)
    cnt_same                     l_i = l_j ⇒ the facets opposite i and j have the same label counts
    Door, door_other             the switch maps doors to doors
    other_lt, other_inv_all      the switch stays in range and is an involution on all indices i < |l|
  Lean 4 core plus ns/Kuhn4. Proofs by hand.
-/
import ns.Kuhn4

namespace Kuhn5
open Kuhn3 Kuhn4

/-- Number of entries equal to k. -/
def cnt (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    match Nat.beq x k with
    | true => cnt k xs + 1
    | false => cnt k xs

/-- Remove entry i. -/
def eraseN : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseN xs i

def bit (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

theorem cnt_cons_t (k x : Nat) (xs : List Nat) (h : Nat.beq x k = true) : cnt k (x :: xs) = cnt k xs + 1 := by
  show (match Nat.beq x k with
    | true => cnt k xs + 1
    | false => cnt k xs) = _
  rw [h]

theorem cnt_cons_f (k x : Nat) (xs : List Nat) (h : Nat.beq x k = false) : cnt k (x :: xs) = cnt k xs := by
  show (match Nat.beq x k with
    | true => cnt k xs + 1
    | false => cnt k xs) = _
  rw [h]

theorem add_succ_comm (a b : Nat) : a + 1 + b = a + b + 1 := by
  rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]

theorem cnt_erase (k : Nat) : ∀ (l : List Nat) (i : Nat), i < l.length →
    cnt k (eraseN l i) + bit (Nat.beq (atN l i) k) = cnt k l
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, 0, _ => by
    show cnt k xs + bit (Nat.beq x k) = cnt k (x :: xs)
    cases hb : Nat.beq x k with
    | true =>
      rw [cnt_cons_t k x xs hb]
      rfl
    | false =>
      rw [cnt_cons_f k x xs hb]
      rfl
  | x :: xs, i + 1, h => by
    have ih := cnt_erase k xs i (Nat.le_of_succ_le_succ h)
    show cnt k (x :: eraseN xs i) + bit (Nat.beq (atN xs i) k) = cnt k (x :: xs)
    cases hb : Nat.beq x k with
    | true =>
      rw [cnt_cons_t k x _ hb, cnt_cons_t k x xs hb, add_succ_comm, ih]
    | false =>
      rw [cnt_cons_f k x _ hb, cnt_cons_f k x xs hb, ih]

theorem add_rcancel : ∀ (a b c : Nat), a + c = b + c → a = b
  | _, _, 0, h => h
  | a, b, c + 1, h => add_rcancel a b c (Nat.succ.inj h)

/-- **Facets opposite two vertices with the same label have the same label counts.** -/
theorem cnt_same (l : List Nat) (i j : Nat) (hi : i < l.length) (hj : j < l.length) (hv : atN l i = atN l j)
    (k : Nat) : cnt k (eraseN l i) = cnt k (eraseN l j) := by
  apply add_rcancel _ _ (bit (Nat.beq (atN l i) k))
  rw [cnt_erase k l i hi]
  rw [hv, cnt_erase k l j hj]

/-- The facet opposite vertex i carries each label k < n exactly once. -/
def Door (n : Nat) (l : List Nat) (i : Nat) : Prop := ∀ k, k < n → cnt k (eraseN l i) = 1

theorem other_cases (l : List Nat) (i : Nat) (hi : i < l.length) :
    findOther l i = i ∨ (findOther l (findOther l i) = i ∧ findOther l i ≠ i ∧
      atN l (findOther l i) = atN l i ∧ findOther l i < l.length) := by
  cases h : idxA (atN l i) l 0 with
  | nil => exact Or.inl (by unfold findOther; rw [h])
  | cons p t =>
    cases t with
    | nil => exact Or.inl (by unfold findOther; rw [h])
    | cons q t' =>
      cases t' with
      | nil =>
        have o := other_inv l i p q hi h
        refine Or.inr ⟨o.1, o.2.1, o.2.2, ?_⟩
        have hm : findOther l i ∈ idxA (atN l i) l 0 := by
          rw [h, other_eq l i p q h]
          cases Nat.beq i p with
          | true => exact List.Mem.tail _ (List.Mem.head _)
          | false => exact List.Mem.head _
        obtain ⟨m, hm', hl, _⟩ := idx_val _ l 0 _ hm
        rw [hm', Nat.zero_add]
        exact hl
      | cons r t'' => exact Or.inl (by unfold findOther; rw [h])

/-- **The switch is an involution and stays in range.** -/
theorem other_inv_all (l : List Nat) (i : Nat) (hi : i < l.length) :
    findOther l (findOther l i) = i ∧ findOther l i < l.length ∧ atN l (findOther l i) = atN l i := by
  cases other_cases l i hi with
  | inl e => rw [e, e]; exact ⟨rfl, hi, rfl⟩
  | inr o => exact ⟨o.1, o.2.2.2, o.2.2.1⟩

/-- **The switch maps doors to doors.** -/
theorem door_other (n : Nat) (l : List Nat) (i : Nat) (hi : i < l.length) (hd : Door n l i) :
    Door n l (findOther l i) := fun k hk => by
  have o := other_inv_all l i hi
  rw [← cnt_same l i (findOther l i) hi o.2.1 o.2.2.symm k]
  exact hd k hk

end Kuhn5

#print axioms Kuhn5.cnt
#print axioms Kuhn5.eraseN
#print axioms Kuhn5.bit
#print axioms Kuhn5.cnt_cons_t
#print axioms Kuhn5.cnt_cons_f
#print axioms Kuhn5.add_succ_comm
#print axioms Kuhn5.cnt_erase
#print axioms Kuhn5.add_rcancel
#print axioms Kuhn5.cnt_same
#print axioms Kuhn5.Door
#print axioms Kuhn5.other_cases
#print axioms Kuhn5.other_inv_all
#print axioms Kuhn5.door_other
