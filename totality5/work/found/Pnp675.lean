/-
  T330 piece 675. found/Pnp675 -- deleting one bit position from lexicographic labels (route (a)-2,
  step (v-b): Valiant's depth reduction, used to cut the block graph of the PPST argument).

  Label the nodes of a directed acyclic graph by bit lists of length l so that labels increase
  lexicographically along every edge (ltL). The class of an edge is the first position where the
  labels of its ends differ (FD). Deleting one position i from every label (del) keeps the order on
  every edge whose class is not i (del_lt): so removing the edges of one class leaves a graph
  labelled by lists of length l - 1, whose paths are half as long. Every increasing pair has a
  class (lt_fd), and deletion shortens a label by one (len_del).
    * ltL, FD, del; lt_fd, del_lt, len_del.
  Written with ASCII forms only. CIC dependence: none.
-/
namespace Found.Pnp675

/-- Lexicographic order on bit lists (false before true). -/
def ltL : List Bool -> List Bool -> Prop
  | [], [] => False
  | [], _ :: _ => False
  | _ :: _, [] => False
  | false :: _, true :: _ => True
  | true :: _, false :: _ => False
  | false :: u, false :: v => ltL u v
  | true :: u, true :: v => ltL u v

/-- The lists first differ at position i. -/
def FD : List Bool -> List Bool -> Nat -> Prop
  | [], _, _ => False
  | _ :: _, [], _ => False
  | a :: _, b :: _, 0 => a = b -> False
  | a :: u, b :: v, i + 1 => a = b /\ FD u v i

/-- Delete position i. -/
def del : Nat -> List Bool -> List Bool
  | _, [] => []
  | 0, _ :: u => u
  | i + 1, a :: u => a :: del i u

theorem lt_fd : forall (u v : List Bool), ltL u v -> Exists fun j => FD u v j
  | [], [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | false :: _, true :: _, _ => ⟨0, fun e => Bool.noConfusion e⟩
  | true :: _, false :: _, h => nomatch h
  | false :: u, false :: v, h => match lt_fd u v h with
    | ⟨j, hj⟩ => ⟨j + 1, rfl, hj⟩
  | true :: u, true :: v, h => match lt_fd u v h with
    | ⟨j, hj⟩ => ⟨j + 1, rfl, hj⟩

theorem lt_cons (a : Bool) (u v : List Bool) (h : ltL u v) : ltL (a :: u) (a :: v) := by
  cases a with
  | false => exact h
  | true => exact h

theorem lt_tail (a : Bool) (u v : List Bool) (h : ltL (a :: u) (a :: v)) : ltL u v := by
  cases a with
  | false => exact h
  | true => exact h

/-- Deleting a position other than the first difference keeps the order. -/
theorem del_lt : forall (u v : List Bool) (i j : Nat), ltL u v -> FD u v j -> (i = j -> False) ->
    ltL (del i u) (del i v)
  | [], _, _, _, _, hf, _ => nomatch hf
  | _ :: _, [], _, _, _, hf, _ => nomatch hf
  | a :: u, b :: v, 0, 0, _, _, hij => absurd rfl hij
  | a :: u, b :: v, i + 1, 0, hl, hf, _ => by
    show ltL (a :: del i u) (b :: del i v)
    cases a with
    | false =>
      cases b with
      | false => exact absurd rfl hf
      | true => exact True.intro
    | true =>
      cases b with
      | false => exact hl
      | true => exact absurd rfl hf
  | a :: u, b :: v, 0, j + 1, hl, hf, _ => by
    show ltL u v
    have hab : a = b := hf.1
    rw [hab] at hl
    exact lt_tail b u v hl
  | a :: u, b :: v, i + 1, j + 1, hl, hf, hij => by
    show ltL (a :: del i u) (b :: del i v)
    have hab : a = b := hf.1
    rw [hab] at hl
    rw [hab]
    exact lt_cons b _ _ (del_lt u v i j (lt_tail b u v hl) hf.2 (fun e => hij (congrArg Nat.succ e)))

theorem len_del : forall (i : Nat) (u : List Bool), i < u.length -> (del i u).length + 1 = u.length
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | i + 1, _ :: u, h => congrArg Nat.succ (len_del i u (Nat.lt_of_succ_lt_succ h))

end Found.Pnp675

#print axioms Found.Pnp675.lt_fd
#print axioms Found.Pnp675.lt_cons
#print axioms Found.Pnp675.lt_tail
#print axioms Found.Pnp675.del_lt
#print axioms Found.Pnp675.len_del
