/-
  hodge/SubsetsIncr.lean — HODGE goal HC-R2a (the Fubini–Study form is canonical, first part): every index list
  of stmt/hodgef/Alg.subsets m b is strictly increasing (stmt/hodgef/Basic.IncrN) with entries below b, so the
  index lists of volForm N m are increasing and at most N.
    mem_app_or, mem_map_ex   membership in append and map
    incr_snoc                appending b to an increasing list below b keeps it increasing
    subsets_incr             the statement
  Lean 4 core plus stmt/hodgef/Alg. Proofs by hand.
-/
import stmt.hodgef.Alg

namespace SubsetsIncr
open Open.HodgeF

theorem mem_app_or {α : Type} {x : α} : ∀ (s t : List α), x ∈ s ++ t → x ∈ s ∨ x ∈ t
  | [], _, h => Or.inr h
  | _ :: s, t, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or s t h' with
      | inl hs => exact Or.inl (List.Mem.tail _ hs)
      | inr ht => exact Or.inr ht

theorem mem_map_ex {α β : Type} {y : β} (f : α → β) : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head _ => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map_ex f l h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

theorem mem_snoc {x b : Nat} : ∀ l : List Nat, x ∈ l ++ [b] → x ∈ l ∨ x = b
  | [], h => by
    cases h with
    | head _ => exact Or.inr rfl
    | tail _ h' => nomatch h'
  | a :: l, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_snoc l h' with
      | inl hl => exact Or.inl (List.Mem.tail _ hl)
      | inr e => exact Or.inr e

/-- **Appending b to an increasing list below b keeps it increasing.** -/
theorem incr_snoc (b : Nat) : ∀ l : List Nat, IncrN l → (∀ i, i ∈ l → i < b) → IncrN (l ++ [b])
  | [], _, _ => trivial
  | [a], _, h => ⟨h a (List.Mem.head _), trivial⟩
  | _ :: c :: l, hI, h => ⟨hI.1, incr_snoc b (c :: l) hI.2 (fun i hi => h i (List.Mem.tail _ hi))⟩

/-- **Every index list of subsets m b is increasing with entries below b.** -/
theorem subsets_incr : ∀ (m b : Nat) (l : List Nat), l ∈ subsets m b → IncrN l ∧ ∀ i, i ∈ l → i < b
  | 0, 0, l, h => by
    have h0 : l ∈ ([[]] : List (List Nat)) := h
    cases h0 with
    | head _ => exact ⟨trivial, fun _ hi => nomatch hi⟩
    | tail _ h' => nomatch h'
  | 0, _ + 1, l, h => by
    have h0 : l ∈ ([[]] : List (List Nat)) := h
    cases h0 with
    | head _ => exact ⟨trivial, fun _ hi => nomatch hi⟩
    | tail _ h' => nomatch h'
  | _ + 1, 0, _, h => by
    have h0 : _ ∈ ([] : List (List Nat)) := h
    exact nomatch h0
  | m + 1, b + 1, l, h => by
    cases mem_app_or _ _ h with
    | inl h1 =>
      obtain ⟨hI, hb⟩ := subsets_incr (m + 1) b l h1
      exact ⟨hI, fun i hi => Nat.lt_succ_of_lt (hb i hi)⟩
    | inr h2 =>
      obtain ⟨l0, h0, e⟩ := mem_map_ex _ _ h2
      obtain ⟨hI, hb⟩ := subsets_incr m b l0 h0
      rw [e]
      refine ⟨incr_snoc b l0 hI hb, fun i hi => ?_⟩
      cases mem_snoc l0 hi with
      | inl h3 => exact Nat.lt_succ_of_lt (hb i h3)
      | inr e3 => rw [e3]; exact Nat.lt_succ_self b

end SubsetsIncr

#print axioms SubsetsIncr.mem_app_or
#print axioms SubsetsIncr.mem_map_ex
#print axioms SubsetsIncr.mem_snoc
#print axioms SubsetsIncr.incr_snoc
#print axioms SubsetsIncr.subsets_incr
