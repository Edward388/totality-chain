/-
  lib/ListLemmas.lean — T46 shared library, cycle 107: list lemmas (axiom-free versions).

  Core's List.length_append, map_append, mem_append, length_map, mem_map, append_assoc, append_nil, length_reverse, mem_cons,
  length_replicate, map_map, length_range, mem_range, mem_filter, length_take … all rely on propext (mem_map, mem_range even on Quot.sound)
  (checked). The same content by list induction:
    len_append, len_map, len_replicate, len_reverse_aux, len_reverse
    append_nil', append_assoc', map_append', map_map', map_id'
    mem_append_l, mem_append_r, mem_append_or, mem_map_of', mem_map_ex, mem_cons_or, mem_singleton
    len_rangeL, mem_rangeL, mem_rangeL_of            (own rangeL n = [0, …, n−1] instead of List.range)
    forall_append, foldr_append
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibList

variable {A B C : Type}

theorem len_append : ∀ (l m : List A), (l ++ m).length = l.length + m.length
  | [], m => by show m.length = 0 + m.length; rw [Nat.zero_add]
  | _ :: l, m => by show (l ++ m).length + 1 = l.length + 1 + m.length; rw [len_append l m, Nat.add_right_comm]

theorem len_map (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map f l)

theorem len_replicate (a : A) : ∀ n, (List.replicate n a).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_replicate a n)

theorem append_nil' : ∀ l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (append_nil' l)

theorem append_assoc' : ∀ (l m k : List A), (l ++ m) ++ k = l ++ (m ++ k)
  | [], _, _ => rfl
  | a :: l, m, k => congrArg (a :: ·) (append_assoc' l m k)

theorem map_append' (f : A → B) : ∀ (l m : List A), (l ++ m).map f = l.map f ++ m.map f
  | [], _ => rfl
  | a :: l, m => congrArg (f a :: ·) (map_append' f l m)

theorem map_map' (g : B → C) (f : A → B) : ∀ l : List A, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => congrArg (g (f a) :: ·) (map_map' g f l)

theorem map_id' : ∀ l : List A, l.map (fun x => x) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (map_id' l)

theorem len_reverse : ∀ l : List A, l.reverse.length = l.length := by
  intro l
  have key : ∀ (l acc : List A), (List.reverseAux l acc).length = l.length + acc.length := by
    intro l
    induction l with
    | nil => intro acc; show acc.length = 0 + acc.length; rw [Nat.zero_add]
    | cons a l ih =>
      intro acc
      show (List.reverseAux l (a :: acc)).length = l.length + 1 + acc.length
      rw [ih]; show l.length + (acc.length + 1) = l.length + 1 + acc.length; rw [Nat.add_right_comm, Nat.add_assoc]
  show (List.reverseAux l []).length = l.length
  rw [key]; rfl

theorem mem_append_l {x : A} {l : List A} (m : List A) (h : x ∈ l) : x ∈ l ++ m := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem mem_append_r {x : A} (l : List A) {m : List A} (h : x ∈ m) : x ∈ l ++ m := by
  induction l with
  | nil => exact h
  | cons a l ih => exact List.Mem.tail a ih

theorem mem_append_or {x : A} : ∀ {l m : List A}, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | a :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_append_or h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h2 => exact Or.inr h2

theorem mem_map_of' (f : A → B) {x : A} : ∀ {l : List A}, x ∈ l → f x ∈ l.map f
  | _ :: _, .head _ => List.Mem.head _
  | a :: _, .tail _ h => List.Mem.tail (f a) (mem_map_of' f h)

theorem mem_map_ex {f : A → B} {y : B} : ∀ {l : List A}, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' => obtain ⟨x, hx, e⟩ := mem_map_ex h'; exact ⟨x, List.Mem.tail a hx, e⟩

theorem mem_cons_or {x a : A} {l : List A} (h : x ∈ a :: l) : x = a ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

theorem mem_singleton {x a : A} (h : x ∈ [a]) : x = a := by
  cases h with
  | head => rfl
  | tail _ h' => exact nomatch h'

/-- [0, …, n − 1] (in increasing order). -/
def rangeL : Nat → List Nat
  | 0 => []
  | n + 1 => rangeL n ++ [n]

theorem len_rangeL : ∀ n, (rangeL n).length = n
  | 0 => rfl
  | n + 1 => by show (rangeL n ++ [n]).length = n + 1; rw [len_append, len_rangeL n]; rfl

theorem mem_rangeL : ∀ {n j : Nat}, j ∈ rangeL n → j < n
  | 0, _, h => nomatch h
  | n + 1, j, h => by
    cases mem_append_or h with
    | inl h1 => exact Nat.lt_succ_of_lt (mem_rangeL h1)
    | inr h2 => rw [mem_singleton h2]; exact Nat.lt_succ_self n

theorem mem_rangeL_of : ∀ {n j : Nat}, j < n → j ∈ rangeL n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl => exact mem_append_l _ (mem_rangeL_of hl)
    | inr he => rw [he]; exact mem_append_r _ (List.Mem.head _)

theorem forall_append {p : A → Prop} {l m : List A} (h1 : ∀ x, x ∈ l → p x) (h2 : ∀ x, x ∈ m → p x) :
    ∀ x, x ∈ l ++ m → p x := fun x hx => by
  cases mem_append_or hx with
  | inl h => exact h1 x h
  | inr h => exact h2 x h

theorem foldr_append (f : A → B → B) (b : B) : ∀ (l m : List A), (l ++ m).foldr f b = l.foldr f (m.foldr f b)
  | [], _ => rfl
  | a :: l, m => congrArg (f a) (foldr_append f b l m)

end LibList

#print axioms LibList.len_append
#print axioms LibList.len_reverse
#print axioms LibList.mem_append_or
#print axioms LibList.mem_map_ex
#print axioms LibList.mem_rangeL
#print axioms LibList.mem_rangeL_of
#print axioms LibList.foldr_append

#print axioms LibList.len_map
#print axioms LibList.len_replicate
#print axioms LibList.append_nil'
#print axioms LibList.append_assoc'
#print axioms LibList.map_append'
#print axioms LibList.map_map'
#print axioms LibList.map_id'
#print axioms LibList.mem_append_l
#print axioms LibList.mem_append_r
#print axioms LibList.mem_map_of'
#print axioms LibList.mem_cons_or
#print axioms LibList.mem_singleton
#print axioms LibList.len_rangeL
#print axioms LibList.forall_append
