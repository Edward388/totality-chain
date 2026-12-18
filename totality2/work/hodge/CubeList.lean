/-
  hodge/CubeList.lean — HODGE goal HC-T3d-3b (the sub-cells of one cell): the list cube d m of the index lists j of
  length d with entries below m (the m^d sub-cubes of side 1/(k m) in one cube of side 1/k, placed by
  hodge/CornerLift.liftC m c j = m c + j). Its members are exactly those lists, and it has m^d entries.
    cube          the list
    cube_mem      a member has length d and entries below m
    cube_of       conversely
    len_fold_eq   the length of a fold of appends of equal length
    cube_len      the number of entries is m^d
  Lean 4 core plus hodge/CornerMem, hodge/CornerLen. Proofs by hand.
-/
import hodge.CornerMem
import hodge.CornerLen

namespace CubeList
open Open.HodgeF CornerMem CornerLen

/-- The index lists of length d with entries below m. -/
def cube : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | d + 1, m => (List.range m).foldl (fun acc i => acc ++ (cube d m).map (fun j => i :: j)) []

theorem loop_lt : ∀ (m : Nat) (l : List Nat) (i : Nat), i ∈ List.range.loop m l → i < m ∨ i ∈ l
  | 0, _, _, h => Or.inr h
  | m + 1, l, i, h => by
    cases loop_lt m (m :: l) i h with
    | inl h1 => exact Or.inl (Nat.lt_succ_of_lt h1)
    | inr h2 =>
      cases h2 with
      | head _ => exact Or.inl (Nat.lt_succ_self m)
      | tail _ h3 => exact Or.inr h3

theorem range_lt (i m : Nat) (h : i ∈ List.range m) : i < m := by
  cases loop_lt m [] i h with
  | inl h1 => exact h1
  | inr h2 => exact nomatch h2

/-- **A member of cube d m has length d and entries below m.** -/
theorem cube_mem : ∀ (d m : Nat) (j : List Nat), j ∈ cube d m → j.length = d ∧ ∀ x, x ∈ j → x < m
  | 0, _, j, h => by
    cases h with
    | head _ => exact ⟨rfl, fun _ hx => nomatch hx⟩
    | tail _ h' => exact nomatch h'
  | d + 1, m, j, h => by
    cases fold_mem _ (List.range m) [] h with
    | inl h0 => exact nomatch h0
    | inr h1 =>
      obtain ⟨i, hi, hj⟩ := h1
      obtain ⟨j0, hj0, e⟩ := mem_map_ex (fun j => i :: j) _ hj
      have ih := cube_mem d m j0 hj0
      rw [e]
      refine ⟨congrArg Nat.succ ih.1, fun x hx => ?_⟩
      cases hx with
      | head _ => exact range_lt i m hi
      | tail _ hx' => exact ih.2 x hx'

/-- **Conversely, every list of length d with entries below m is in cube d m.** -/
theorem cube_of : ∀ (d m : Nat) (j : List Nat), j.length = d → (∀ x, x ∈ j → x < m) → j ∈ cube d m
  | 0, _, [], _, _ => List.Mem.head _
  | 0, _, _ :: _, hl, _ => Nat.noConfusion hl
  | _ + 1, _, [], hl, _ => Nat.noConfusion hl
  | d + 1, m, i :: j0, hl, hx => by
    have h0 : j0 ∈ cube d m := cube_of d m j0 (Nat.succ.inj hl) (fun x h => hx x (List.Mem.tail _ h))
    exact fold_in (fun i => (cube d m).map (fun j => i :: j)) (List.range m) [] i
      (range_mem i m (hx i (List.Mem.head _))) (map_mem (fun j => i :: j) _ h0)

/-- The length of a fold of appends of lists of length B. -/
theorem len_fold_eq {β : Type} (F : Nat → List β) (B : Nat) (hF : ∀ i, (F i).length = B) :
    ∀ (l : List Nat) (acc : List β),
      (l.foldl (fun acc i => acc ++ F i) acc).length = acc.length + B * l.length
  | [], _ => rfl
  | i :: l, acc => by
    show (l.foldl (fun acc i => acc ++ F i) (acc ++ F i)).length = acc.length + (B * l.length + B)
    rw [len_fold_eq F B hF l (acc ++ F i), len_app, hF i, Nat.add_assoc, Nat.add_comm B]

/-- **cube d m has m^d entries.** -/
theorem cube_len : ∀ d m : Nat, (cube d m).length = m ^ d
  | 0, _ => rfl
  | d + 1, m => by
    show ((List.range m).foldl (fun acc i => acc ++ (cube d m).map (fun j => i :: j)) []).length = m ^ d * m
    have e := len_fold_eq (fun i => (cube d m).map (fun j => i :: j)) (cube d m).length
      (fun i => len_map _ _) (List.range m) []
    rw [len_range, cube_len d m] at e
    exact e.trans (Nat.zero_add _)

end CubeList

#print axioms CubeList.loop_lt
#print axioms CubeList.range_lt
#print axioms CubeList.cube_mem
#print axioms CubeList.cube_of
#print axioms CubeList.len_fold_eq
#print axioms CubeList.cube_len
