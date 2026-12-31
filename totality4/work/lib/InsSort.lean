/-
  lib/InsSort.lean — T46 shared library, cycle 144: insertion sort and its correctness (lists of naturals).

    ins, isort          insertion sort via Nat.ble
    Sorted              adjacent elements are ≤
    isort_sorted        sorted
    cnt, isort_cnt      each value occurs equally often (hence the same multiset)
    isort_len           length preserved
  (totality3 LANGLANDS cycle 24 "sorting — needs a sorting algorithm and its correctness".)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BoolNat

namespace LibISort
open LibBoolNat

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => cond (Nat.ble a b) (a :: b :: l) (b :: ins a l)

def isort : List Nat → List Nat
  | [] => []
  | a :: l => ins a (isort l)

def Sorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≤ b ∧ Sorted (b :: l)

/-- If the head is ≥ a, prepending a to a sorted list keeps it sorted. -/
theorem sorted_cons {a b : Nat} {l : List Nat} (h : a ≤ b) (hs : Sorted (b :: l)) : Sorted (a :: b :: l) := ⟨h, hs⟩

/-- The head of ins is either a or the original head. -/
theorem ins_head (a b : Nat) (l : List Nat) : ∃ c t, ins a (b :: l) = c :: t ∧ (c = a ∨ c = b) := by
  show ∃ c t, cond (Nat.ble a b) (a :: b :: l) (b :: ins a l) = c :: t ∧ (c = a ∨ c = b)
  cases h : Nat.ble a b
  · exact ⟨b, ins a l, rfl, Or.inr rfl⟩
  · exact ⟨a, b :: l, rfl, Or.inl rfl⟩

theorem ins_sorted (a : Nat) : ∀ l, Sorted l → Sorted (ins a l)
  | [], _ => trivial
  | [b], _ => by
    show Sorted (cond (Nat.ble a b) [a, b] (b :: ins a []))
    cases h : Nat.ble a b
    · exact ⟨Nat.le_of_lt (ble_gt h), trivial⟩
    · exact ⟨ble_le h, trivial⟩
  | b :: c :: l, ⟨hbc, hs⟩ => by
    show Sorted (cond (Nat.ble a b) (a :: b :: c :: l) (b :: ins a (c :: l)))
    cases h : Nat.ble a b
    · -- b < a: b :: ins a (c :: l)
      have ih := ins_sorted a (c :: l) hs
      obtain ⟨d, t, e, hd⟩ := ins_head a c l
      show Sorted (b :: ins a (c :: l))
      rw [e] at ih ⊢
      refine ⟨?_, ih⟩
      cases hd with
      | inl h1 => rw [h1]; exact Nat.le_of_lt (ble_gt h)
      | inr h2 => rw [h2]; exact hbc
    · exact ⟨ble_le h, hbc, hs⟩

theorem isort_sorted : ∀ l, Sorted (isort l)
  | [] => trivial
  | a :: l => ins_sorted a (isort l) (isort_sorted l)

def cnt (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => cond (Nat.beq x a) 1 0 + cnt x l

theorem ins_cnt (x a : Nat) : ∀ l, cnt x (ins a l) = cond (Nat.beq x a) 1 0 + cnt x l
  | [] => rfl
  | b :: l => by
    unfold ins
    cases Nat.ble a b
    · show cond (Nat.beq x b) 1 0 + cnt x (ins a l) = cond (Nat.beq x a) 1 0 + (cond (Nat.beq x b) 1 0 + cnt x l)
      rw [ins_cnt x a l, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (cond (Nat.beq x b) 1 0)]
    · rfl

theorem isort_cnt (x : Nat) : ∀ l, cnt x (isort l) = cnt x l
  | [] => rfl
  | a :: l => by
    show cnt x (ins a (isort l)) = cond (Nat.beq x a) 1 0 + cnt x l
    rw [ins_cnt, isort_cnt x l]

theorem ins_len (a : Nat) : ∀ l, (ins a l).length = l.length + 1
  | [] => rfl
  | b :: l => by
    unfold ins
    cases Nat.ble a b
    · show (ins a l).length + 1 = l.length + 1 + 1; rw [ins_len a l]
    · rfl

theorem isort_len : ∀ l, (isort l).length = l.length
  | [] => rfl
  | a :: l => by show (ins a (isort l)).length = l.length + 1; rw [ins_len, isort_len l]

example : isort [5, 3, 8, 1, 3] = [1, 3, 3, 5, 8] := by decide

end LibISort

#print axioms LibISort.isort_sorted
#print axioms LibISort.isort_cnt
#print axioms LibISort.isort_len
#print axioms LibISort.ins_sorted

#print axioms LibISort.sorted_cons
#print axioms LibISort.ins_head
#print axioms LibISort.ins_cnt
#print axioms LibISort.ins_len
