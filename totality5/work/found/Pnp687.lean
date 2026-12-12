/-
  T330 piece 687. found/Pnp687 -- a forward graph given by predecessor lists is labelled for the
  depth reduction (route (a)-2, step (v): the PPST block graph enters Valiant's lemma).

  The graph on the nodes 0, ..., q - 1 has the edges i -> j for i in pr j. allE l q pr lists them
  with the binary labels of Pnp686. If q <= 2^l and every predecessor is smaller, every edge goes up
  lexicographically with labels of length l (allE_inc), and the number of edges is the sum of the
  in-degrees (len_allE). So Pnp684.short_paths applies: dropping few edges leaves only paths with
  few nodes.
    * edgesTo, allE, sumD; mem_app_inv, len_app, mem_edgesTo, mem_allE, allE_inc, len_edgesTo, len_allE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp686
import found.Pnp680

namespace Found.Pnp687

open Found.Pnp675 (ltL)
open Found.Pnp676 (p2)
open Found.Pnp680 (Inc)
open Found.Pnp686 (bin len_bin bin_lt)

theorem mem_app_inv {β : Type} {x : β} : forall (l1 l2 : List β), x ∈ l1 ++ l2 -> x ∈ l1 \/ x ∈ l2
  | [], _, h => Or.inr h
  | y :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head l1)
    | tail _ h' =>
      cases mem_app_inv l1 l2 h' with
      | inl q => exact Or.inl (List.Mem.tail y q)
      | inr q => exact Or.inr q

theorem len_app {β : Type} : forall (A B : List β), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_assoc, Nat.add_comm B.length 1, <- Nat.add_assoc]

/-- The edges into node j. -/
def edgesTo (l j : Nat) : List Nat -> List (List Bool × List Bool)
  | [] => []
  | i :: is => (bin l i, bin l j) :: edgesTo l j is

/-- All edges into the nodes 0, ..., q - 1. -/
def allE (l : Nat) (pr : Nat -> List Nat) : Nat -> List (List Bool × List Bool)
  | 0 => []
  | q + 1 => allE l pr q ++ edgesTo l q (pr q)

/-- The sum of the in-degrees. -/
def sumD (pr : Nat -> List Nat) : Nat -> Nat
  | 0 => 0
  | q + 1 => sumD pr q + (pr q).length

theorem mem_edgesTo (l j : Nat) : forall (is : List Nat) (e : List Bool × List Bool), e ∈ edgesTo l j is ->
    Exists fun i => i ∈ is /\ e = (bin l i, bin l j)
  | [], _, h => nomatch h
  | i :: is, e, h => by
    cases h with
    | head => exact ⟨i, List.Mem.head is, rfl⟩
    | tail _ h' =>
      obtain ⟨i', hi, he⟩ := mem_edgesTo l j is e h'
      exact ⟨i', List.Mem.tail i hi, he⟩

theorem mem_allE (l : Nat) (pr : Nat -> List Nat) : forall (q : Nat) (e : List Bool × List Bool), e ∈ allE l pr q ->
    Exists fun j => j < q /\ Exists fun i => i ∈ pr j /\ e = (bin l i, bin l j)
  | 0, _, h => nomatch h
  | q + 1, e, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨j, hj, r⟩ := mem_allE l pr q e h1
      exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    | inr h2 =>
      obtain ⟨i, hi, he⟩ := mem_edgesTo l q (pr q) e h2
      exact ⟨q, Nat.lt_succ_self q, i, hi, he⟩

/-- With q <= 2^l and smaller predecessors, every edge goes up with labels of length l. -/
theorem allE_inc (l q : Nat) (pr : Nat -> List Nat) (hq : q <= p2 l)
    (hpr : forall j, j < q -> forall i, i ∈ pr j -> i < j) : Inc l (allE l pr q) := fun e he => by
  obtain ⟨j, hj, i, hi, ee⟩ := mem_allE l pr q e he
  rw [ee]
  have hij := hpr j hj i hi
  have hjl : j < p2 l := Nat.lt_of_lt_of_le hj hq
  exact ⟨len_bin l i, len_bin l j, bin_lt l i j (Nat.lt_trans hij hjl) hjl hij⟩

theorem len_edgesTo (l j : Nat) : forall is : List Nat, (edgesTo l j is).length = is.length
  | [] => rfl
  | _ :: is => congrArg Nat.succ (len_edgesTo l j is)

theorem len_allE (l : Nat) (pr : Nat -> List Nat) : forall q, (allE l pr q).length = sumD pr q
  | 0 => rfl
  | q + 1 => by
    show (allE l pr q ++ edgesTo l q (pr q)).length = sumD pr q + (pr q).length
    rw [len_app, len_allE l pr q, len_edgesTo]

end Found.Pnp687

#print axioms Found.Pnp687.mem_app_inv
#print axioms Found.Pnp687.len_app
#print axioms Found.Pnp687.mem_edgesTo
#print axioms Found.Pnp687.mem_allE
#print axioms Found.Pnp687.allE_inc
#print axioms Found.Pnp687.len_edgesTo
#print axioms Found.Pnp687.len_allE
