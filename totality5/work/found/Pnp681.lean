/-
  T330 piece 681. found/Pnp681 -- one round of Valiant's depth reduction as a transformation of the
  edge list (route (a)-2, step (v-b)).

  rnd m E drops the edges of class m and deletes position m from the labels of the others. The
  edges kept and the edges dropped add up to all edges (rnd_len: |rnd m E| + cntE m E = |E|), and for
  the class m of Pnp680.reduce_once the new list again increases, with labels one shorter
  (rnd_inc). Iterating rnd removes few edges in total while the labels, and so the longest path,
  shrink.
    * isM, rnd; ind_self, ind_ne, rnd_len, rnd_mem, rnd_inc, round.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp680

namespace Found.Pnp681

open Found.Pnp675 (ltL del)
open Found.Pnp677 (fdN)
open Found.Pnp678 (ind isC cntE beq_self)
open Found.Pnp680 (Inc reduce_once)

/-- The edge has class m. -/
def isM (m : Nat) (e : List Bool × List Bool) : Bool := match fdN e.1 e.2 with
  | none => false
  | some j => Nat.beq j m

/-- Drop the edges of class m and delete position m from the others. -/
def rnd (m : Nat) : List (List Bool × List Bool) -> List (List Bool × List Bool)
  | [] => []
  | e :: E => match isM m e with
    | true => rnd m E
    | false => (del m e.1, del m e.2) :: rnd m E

theorem isC_of (m : Nat) (e : List Bool × List Bool) : isC m e = (match isM m e with
    | true => 1
    | false => 0) := by
  show (match fdN e.1 e.2 with
    | none => 0
    | some j => ind j m) = (match (match fdN e.1 e.2 with
      | none => false
      | some j => Nat.beq j m) with
    | true => 1
    | false => 0)
  cases fdN e.1 e.2 with
  | none => rfl
  | some j =>
    show (match Nat.beq j m with
      | true => 1
      | false => 0) = _
    rfl

theorem rnd_len (m : Nat) : forall E : List (List Bool × List Bool), (rnd m E).length + cntE m E = E.length
  | [] => rfl
  | e :: E => by
    have ih := rnd_len m E
    show (rnd m (e :: E)).length + (isC m e + cntE m E) = E.length + 1
    rw [isC_of]
    show (match isM m e with
      | true => rnd m E
      | false => (del m e.1, del m e.2) :: rnd m E).length + ((match isM m e with
      | true => 1
      | false => 0) + cntE m E) = E.length + 1
    cases isM m e with
    | true =>
      show (rnd m E).length + (1 + cntE m E) = E.length + 1
      rw [<- ih, Nat.add_comm 1, Nat.add_assoc]
    | false =>
      show (rnd m E).length + 1 + (0 + cntE m E) = E.length + 1
      rw [<- ih, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1, <- Nat.add_assoc]

theorem rnd_mem (m : Nat) : forall (E : List (List Bool × List Bool)) (f : List Bool × List Bool), f ∈ rnd m E ->
    Exists fun e => e ∈ E /\ isM m e = false /\ f = (del m e.1, del m e.2)
  | [], _, h => nomatch h
  | e :: E, f, h => by
    revert h
    show f ∈ (match isM m e with
      | true => rnd m E
      | false => (del m e.1, del m e.2) :: rnd m E) ->
      Exists fun e' => e' ∈ e :: E /\ isM m e' = false /\ f = (del m e'.1, del m e'.2)
    cases hm : isM m e with
    | true =>
      intro h
      obtain ⟨e', h1, h2, h3⟩ := rnd_mem m E f h
      exact ⟨e', List.Mem.tail e h1, h2, h3⟩
    | false =>
      intro h
      cases h with
      | head => exact ⟨e, List.Mem.head E, hm, rfl⟩
      | tail _ h' =>
        obtain ⟨e', h1, h2, h3⟩ := rnd_mem m E f h'
        exact ⟨e', List.Mem.tail e h1, h2, h3⟩

theorem not_cls (m : Nat) (e : List Bool × List Bool) (h : isM m e = false) : fdN e.1 e.2 = some m -> False := by
  intro q
  revert h
  show (match fdN e.1 e.2 with
    | none => false
    | some j => Nat.beq j m) = false -> False
  rw [q]
  show Nat.beq m m = false -> False
  rw [beq_self m]
  exact fun h => Bool.noConfusion h

/-- One round: a class m with (l + 1) |dropped| <= |E|, and the kept edges increase with labels of length l. -/
theorem round (l : Nat) (E : List (List Bool × List Bool)) (h : Inc (l + 1) E) :
    Exists fun m => (l + 1) * cntE m E <= E.length /\ (rnd m E).length + cntE m E = E.length /\
      Inc l (rnd m E) := by
  obtain ⟨m, _, hc, hk⟩ := reduce_once l E h
  refine ⟨m, hc, rnd_len m E, fun f hf => ?_⟩
  obtain ⟨e, he, hm, ef⟩ := rnd_mem m E f hf
  rw [ef]
  exact hk e he (not_cls m e hm)

end Found.Pnp681

#print axioms Found.Pnp681.isC_of
#print axioms Found.Pnp681.rnd_len
#print axioms Found.Pnp681.rnd_mem
#print axioms Found.Pnp681.not_cls
#print axioms Found.Pnp681.round
