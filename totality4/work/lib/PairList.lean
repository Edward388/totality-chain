/-
  lib/PairList.lean — T46 shared library: the product of two lists, with axiom-free list lemmas
  (core List.length_append / List.mem_append go through propext):
    len_app, mem_app_l, mem_app_r, mem_app_cases    append
    row a M = [(a, b) | b ∈ M],  pairs L M = [(a, b) | a ∈ L, b ∈ M]
    len_pairs        |pairs L M| = |L| · |M|
    mem_pairs        (a, b) ∈ pairs L M ⇒ a ∈ L ∧ b ∈ M
    dist_app, dist_row, dist_pairs     distinctness
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadField

namespace LibPairList
open LibPoly

variable {R S : Type}

theorem len_app : ∀ (l1 l2 : List R), (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | a :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_app l1 l2]; lib_nat

theorem mem_app_l (x : R) : ∀ (l1 l2 : List R), x ∈ l1 → x ∈ l1 ++ l2
  | [], _, h => nomatch h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l x l1 l2 h')

theorem mem_app_r (x : R) : ∀ (l1 l2 : List R), x ∈ l2 → x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: l1, l2, h => List.Mem.tail _ (mem_app_r x l1 l2 h)

theorem mem_app_cases (x : R) : ∀ (l1 l2 : List R), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      match mem_app_cases x l1 l2 h' with
      | Or.inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | Or.inr h2 => exact Or.inr h2

theorem dist_app : ∀ (l1 l2 : List R), Dist l1 → Dist l2 → (∀ a, a ∈ l1 → ∀ b, b ∈ l2 → a ≠ b) → Dist (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, ⟨ha, h1⟩, h2, hd => ⟨fun b hb => match mem_app_cases b l1 l2 hb with
      | Or.inl h => ha b h
      | Or.inr h => fun e => hd a (List.Mem.head _) b h e.symm,
    dist_app l1 l2 h1 h2 (fun x hx y hy => hd x (List.Mem.tail _ hx) y hy)⟩

def row (a : R) : List S → List (R × S)
  | [] => []
  | b :: M => (a, b) :: row a M

def pairs : List R → List S → List (R × S)
  | [], _ => []
  | a :: L, M => row a M ++ pairs L M

theorem len_row (a : R) : ∀ M : List S, (row a M).length = M.length
  | [] => rfl
  | _ :: M => by show (row a M).length + 1 = M.length + 1; rw [len_row a M]

theorem len_pairs (M : List S) : ∀ L : List R, (pairs L M).length = L.length * M.length
  | [] => (Nat.zero_mul _).symm
  | a :: L => by
    show (row a M ++ pairs L M).length = (L.length + 1) * M.length
    rw [len_app, len_row, len_pairs M L]; lib_nat

theorem mem_row (a : R) (x : R × S) : ∀ M : List S, x ∈ row a M → x.1 = a ∧ x.2 ∈ M
  | [], h => nomatch h
  | _ :: M, h => by
    cases h with
    | head => exact ⟨rfl, List.Mem.head _⟩
    | tail _ h' => match mem_row a x M h' with
      | ⟨h1, h2⟩ => exact ⟨h1, List.Mem.tail _ h2⟩

theorem mem_pairs (x : R × S) (M : List S) : ∀ L : List R, x ∈ pairs L M → x.1 ∈ L ∧ x.2 ∈ M
  | [], h => nomatch h
  | a :: L, h => match mem_app_cases x (row a M) (pairs L M) h with
    | Or.inl h1 => match mem_row a x M h1 with
      | ⟨e, h2⟩ => ⟨by rw [e]; exact List.Mem.head _, h2⟩
    | Or.inr h1 => match mem_pairs x M L h1 with
      | ⟨h2, h3⟩ => ⟨List.Mem.tail _ h2, h3⟩

theorem dist_row (a : R) : ∀ M : List S, Dist M → Dist (row a M)
  | [], _ => trivial
  | _ :: M, ⟨hb, hM⟩ => ⟨fun x hx e => match mem_row a x M hx with
      | ⟨_, h2⟩ => hb x.2 h2 (congrArg Prod.snd e), dist_row a M hM⟩

theorem dist_pairs (M : List S) (hM : Dist M) : ∀ L : List R, Dist L → Dist (pairs L M)
  | [], _ => trivial
  | a :: L, ⟨ha, hL⟩ => dist_app _ _ (dist_row a M hM) (dist_pairs M hM L hL) (fun x hx y hy e =>
      match mem_row a x M hx, mem_pairs y M L hy with
      | ⟨h1, _⟩, ⟨h3, _⟩ => ha y.1 h3 (by rw [← e, h1]))

end LibPairList

#print axioms LibPairList.len_app
#print axioms LibPairList.mem_app_l
#print axioms LibPairList.mem_app_r
#print axioms LibPairList.mem_app_cases
#print axioms LibPairList.dist_app
#print axioms LibPairList.len_row
#print axioms LibPairList.len_pairs
#print axioms LibPairList.mem_row
#print axioms LibPairList.mem_pairs
#print axioms LibPairList.dist_row
#print axioms LibPairList.dist_pairs
