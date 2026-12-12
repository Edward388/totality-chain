/-
  ns/Kuhn4.lean — T37 goal NS-CN1c-2 (first piece): the door switch inside one simplex. For the label list l of a
  simplex (one label per vertex), the vertices carrying the label of vertex i are listed by idxA; when there are
  exactly two of them, findOther gives the other one, and findOther is an involution with the same label:
    idxA, findOther          indices with a given label (in increasing order), the other index
    idx_val                  q ∈ idxA v l k ⇒ q = k + m with l_m = v
    idx_mem                  m < |l| ⇒ k + m ∈ idxA l_m l k
    idx_two                  idxA v l k = [p, q] ⇒ p < q
    other_inv                idxA l_i l 0 = [p, q] ⇒ findOther (findOther i) = i, findOther i ≠ i,
                             l_{findOther i} = l_i
  Lean 4 core plus ns/Kuhn3. Proofs by hand.
-/
import ns.Kuhn3

namespace Kuhn4
open Kuhn3

/-- The indices k, k + 1, … of the entries of l equal to v. -/
def idxA (v : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, k =>
    match Nat.beq x v with
    | true => k :: idxA v xs (k + 1)
    | false => idxA v xs (k + 1)

/-- The other index carrying the label of index i (i itself unless there are exactly two). -/
def findOther (l : List Nat) (i : Nat) : Nat :=
  match idxA (atN l i) l 0 with
  | [] => i
  | [_] => i
  | [p, q] =>
    match Nat.beq i p with
    | true => q
    | false => p
  | _ :: _ :: _ :: _ => i

theorem add_one_add (k m : Nat) : k + 1 + m = k + (m + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 m]

theorem idx_val (v : Nat) : ∀ (l : List Nat) (k q : Nat), q ∈ idxA v l k →
    ∃ m, q = k + m ∧ m < l.length ∧ atN l m = v
  | [], _, _, h => nomatch h
  | x :: xs, k, q, h => by
    cases hb : Nat.beq x v with
    | true =>
      have h' : q ∈ k :: idxA v xs (k + 1) := by
        have e : idxA v (x :: xs) k = k :: idxA v xs (k + 1) := by
          show (match Nat.beq x v with
            | true => k :: idxA v xs (k + 1)
            | false => idxA v xs (k + 1)) = _
          rw [hb]
        rw [← e]; exact h
      cases h' with
      | head => exact ⟨0, rfl, Nat.succ_pos _, eq_of_beq x v hb⟩
      | tail _ h2 =>
        obtain ⟨m, hm, hl, hv⟩ := idx_val v xs (k + 1) q h2
        exact ⟨m + 1, hm.trans (add_one_add k m), Nat.succ_lt_succ hl, hv⟩
    | false =>
      have h' : q ∈ idxA v xs (k + 1) := by
        have e : idxA v (x :: xs) k = idxA v xs (k + 1) := by
          show (match Nat.beq x v with
            | true => k :: idxA v xs (k + 1)
            | false => idxA v xs (k + 1)) = _
          rw [hb]
        rw [← e]; exact h
      obtain ⟨m, hm, hl, hv⟩ := idx_val v xs (k + 1) q h'
      exact ⟨m + 1, hm.trans (add_one_add k m), Nat.succ_lt_succ hl, hv⟩

theorem idx_mem : ∀ (l : List Nat) (k m : Nat), m < l.length → k + m ∈ idxA (atN l m) l k
  | [], _, _, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, k, 0, _ => by
    show k ∈ (match Nat.beq x x with
      | true => k :: idxA x xs (k + 1)
      | false => idxA x xs (k + 1))
    rw [beq_self x]
    exact List.Mem.head _
  | x :: xs, k, m + 1, h => by
    have ih := idx_mem xs (k + 1) m (Nat.le_of_succ_le_succ h)
    rw [add_one_add] at ih
    show k + (m + 1) ∈ (match Nat.beq x (atN xs m) with
      | true => k :: idxA (atN xs m) xs (k + 1)
      | false => idxA (atN xs m) xs (k + 1))
    cases Nat.beq x (atN xs m) with
    | true => exact List.Mem.tail _ ih
    | false => exact ih

theorem idx_lb (v : Nat) (l : List Nat) (k q : Nat) (h : q ∈ idxA v l k) : k ≤ q := by
  obtain ⟨m, hm, _, _⟩ := idx_val v l k q h
  rw [hm]
  exact Nat.le_add_right k m

theorem idx_two (v : Nat) : ∀ (l : List Nat) (k p q : Nat), idxA v l k = [p, q] → p < q
  | [], _, _, _, h => nomatch h
  | x :: xs, k, p, q, h => by
    cases hb : Nat.beq x v with
    | true =>
      have e : idxA v (x :: xs) k = k :: idxA v xs (k + 1) := by
        show (match Nat.beq x v with
          | true => k :: idxA v xs (k + 1)
          | false => idxA v xs (k + 1)) = _
        rw [hb]
      rw [e] at h
      have h1 : k = p := (List.cons.inj h).1
      have h2 : idxA v xs (k + 1) = [q] := (List.cons.inj h).2
      have hq : q ∈ idxA v xs (k + 1) := by rw [h2]; exact List.Mem.head _
      rw [← h1]
      exact idx_lb v xs (k + 1) q hq
    | false =>
      have e : idxA v (x :: xs) k = idxA v xs (k + 1) := by
        show (match Nat.beq x v with
          | true => k :: idxA v xs (k + 1)
          | false => idxA v xs (k + 1)) = _
        rw [hb]
      rw [e] at h
      exact idx_two v xs (k + 1) p q h

theorem beq_of_lt : ∀ p q : Nat, p < q → Nat.beq q p = false
  | _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _ => rfl
  | p + 1, q + 1, h => beq_of_lt p q (Nat.le_of_succ_le_succ h)

theorem ne_of_lt' {p q : Nat} (h : p < q) : q ≠ p := fun e => by
  rw [e] at h
  exact Nat.not_succ_le_self p h

theorem mem_two {x p q : Nat} (h : x ∈ [p, q]) : x = p ∨ x = q := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' =>
    cases h' with
    | head => exact Or.inr rfl
    | tail _ h'' => exact nomatch h''

theorem other_eq (l : List Nat) (i p q : Nat) (h : idxA (atN l i) l 0 = [p, q]) :
    findOther l i = (match Nat.beq i p with
      | true => q
      | false => p) := by
  unfold findOther
  rw [h]

/-- **The door switch is an involution** when the label of vertex i is carried by exactly two vertices. -/
theorem other_inv (l : List Nat) (i p q : Nat) (hi : i < l.length) (h : idxA (atN l i) l 0 = [p, q]) :
    findOther l (findOther l i) = i ∧ findOther l i ≠ i ∧ atN l (findOther l i) = atN l i := by
  have hpq : p < q := idx_two _ l 0 p q h
  have hm : i ∈ idxA (atN l i) l 0 := by
    have t := idx_mem l 0 i hi
    rw [Nat.zero_add] at t
    exact t
  have vp : atN l p = atN l i := by
    have t : p ∈ idxA (atN l i) l 0 := by rw [h]; exact List.Mem.head _
    obtain ⟨m, hm', _, hv⟩ := idx_val _ l 0 p t
    rw [hm', Nat.zero_add]; exact hv
  have vq : atN l q = atN l i := by
    have t : q ∈ idxA (atN l i) l 0 := by rw [h]; exact List.Mem.tail _ (List.Mem.head _)
    obtain ⟨m, hm', _, hv⟩ := idx_val _ l 0 q t
    rw [hm', Nat.zero_add]; exact hv
  have hP : idxA (atN l p) l 0 = [p, q] := by rw [vp]; exact h
  have hQ : idxA (atN l q) l 0 = [p, q] := by rw [vq]; exact h
  rw [h] at hm
  cases mem_two hm with
  | inl e =>
    rw [e]
    have o1 : findOther l p = q := by rw [other_eq l p p q hP, beq_self p]
    have o2 : findOther l q = p := by rw [other_eq l q p q hQ, beq_of_lt p q hpq]
    rw [o1, o2]
    exact ⟨rfl, ne_of_lt' hpq, vq.trans vp.symm⟩
  | inr e =>
    rw [e]
    have o1 : findOther l q = p := by rw [other_eq l q p q hQ, beq_of_lt p q hpq]
    have o2 : findOther l p = q := by rw [other_eq l p p q hP, beq_self p]
    rw [o1, o2]
    exact ⟨rfl, fun e' => ne_of_lt' hpq e'.symm, vp.trans vq.symm⟩

end Kuhn4

#print axioms Kuhn4.idxA
#print axioms Kuhn4.findOther
#print axioms Kuhn4.add_one_add
#print axioms Kuhn4.idx_val
#print axioms Kuhn4.idx_mem
#print axioms Kuhn4.idx_lb
#print axioms Kuhn4.idx_two
#print axioms Kuhn4.beq_of_lt
#print axioms Kuhn4.ne_of_lt'
#print axioms Kuhn4.mem_two
#print axioms Kuhn4.other_eq
#print axioms Kuhn4.other_inv
