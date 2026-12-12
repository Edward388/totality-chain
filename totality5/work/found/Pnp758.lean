/-
  T330 piece 758. found/Pnp758 -- the recomputation of a block from its cone, with a table
  (route (a)-2, step (vi): the deterministic work of the universal player).

  The universal player recomputes block j from the guesses on J by walking a list ls of blocks in
  order and storing each value in a table (memo; one local rule per entry of ls). The list must be
  closed: every block of ls outside J has its predecessors stored before it (Closed). Then every
  stored block holds its recomputed value uJ (memo_ok), so the work of recomputing j is the length
  of a closed list ending in j: the cone of j outside J. No distinctness of ls is needed, since a
  block stored twice is stored with the same value.
    * updA, valJ, memo, Closed; eq_of_beq', updA_same, updA_other, valJ_ok, memo_ok, mem_app_last, memo_last.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp755

namespace Found.Pnp758

open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp755 (uJ compJ_eq)

theorem eq_of_beq' : forall i j : Nat, Nat.beq i j = true -> i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | i + 1, j + 1, h => congrArg Nat.succ (eq_of_beq' i j h)

/-- The table t with entry j set to v. -/
def updA {α : Type} (t : Nat -> α) (j : Nat) (v : α) : Nat -> α :=
  fun i => match Nat.beq i j with
    | true => v
    | false => t i

theorem updA_same {α : Type} (t : Nat -> α) (j : Nat) (v : α) : updA t j v j = v := by
  show (match Nat.beq j j with | true => v | false => t j) = v
  rw [Found.Pnp10.beq_refl]

theorem updA_other {α : Type} (t : Nat -> α) (j : Nat) (v : α) (i : Nat) (h : Nat.beq i j = false) :
    updA t j v i = t i := by
  show (match Nat.beq i j with | true => v | false => t i) = t i
  rw [h]

theorem mem_app_last : forall (ls : List Nat) (j : Nat), j ∈ ls ++ [j]
  | [], _ => List.Mem.head []
  | a :: ls, j => List.Mem.tail a (mem_app_last ls j)

section
variable {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)

/-- The value of block j read from the table t. -/
def valJ (t : Nat -> α) (j : Nat) : α :=
  match J j with
  | true => g j
  | false => F j (look t (pr j))

/-- Walk the list, storing each value. -/
def memo : List Nat -> (Nat -> α) -> Nat -> α
  | [], t => t
  | j :: ls, t => memo ls (updA t j (valJ pr F J g t j))

/-- Every block of the list outside J has its predecessors among the blocks stored before it. -/
def Closed : List Nat -> List Nat -> Prop
  | _, [] => True
  | done, j :: ls => (J j = false -> forall i, i ∈ pr j -> i ∈ done) /\ Closed (j :: done) ls

theorem valJ_ok (hpr : forall j i, i ∈ pr j -> i < j) (t : Nat -> α) (j : Nat)
    (ht : J j = false -> forall i, i ∈ pr j -> t i = uJ d pr F J g i) :
    valJ pr F J g t j = uJ d pr F J g j := by
  show valJ pr F J g t j = (match J j with
    | true => g j
    | false => F j (look (compJ d pr F J g j) (pr j)))
  unfold valJ
  cases e : J j with
  | true => rfl
  | false =>
    show F j (look t (pr j)) = F j (look (compJ d pr F J g j) (pr j))
    rw [look_congr t (compJ d pr F J g j) (pr j) (fun i hi => (ht e i hi).trans
      (compJ_eq d pr F J g hpr (i + 1) j i (Nat.lt_succ_self i) (hpr j i hi)))]

theorem memo_ok (hpr : forall j i, i ∈ pr j -> i < j) :
    forall (ls done : List Nat) (t : Nat -> α), Closed pr J done ls ->
      (forall i, i ∈ done -> t i = uJ d pr F J g i) ->
      forall i, (i ∈ done \/ i ∈ ls) -> memo pr F J g ls t i = uJ d pr F J g i
  | [], _, t, _, ht, i, hi => by
    cases hi with
    | inl h => exact ht i h
    | inr h => cases h
  | j :: ls, done, t, hc, ht, i, hi => by
    have hv : valJ pr F J g t j = uJ d pr F J g j :=
      valJ_ok d pr F J g hpr t j (fun e i' hi' => ht i' (hc.1 e i' hi'))
    have ht' : forall i', i' ∈ j :: done -> updA t j (valJ pr F J g t j) i' = uJ d pr F J g i' := by
      intro i' hi'
      cases e : Nat.beq i' j with
      | true => rw [eq_of_beq' i' j e, updA_same]; exact hv
      | false =>
        rw [updA_other t j _ i' e]
        cases hi' with
        | head => rw [Found.Pnp10.beq_refl] at e; exact Bool.noConfusion e
        | tail _ h => exact ht i' h
    refine memo_ok hpr ls (j :: done) _ hc.2 ht' i ?_
    cases hi with
    | inl h => exact Or.inl (List.Mem.tail j h)
    | inr h =>
      cases h with
      | head => exact Or.inl (List.Mem.head done)
      | tail _ h => exact Or.inr h

/-- A closed list from the empty table recomputes its last block. -/
theorem memo_last (hpr : forall j i, i ∈ pr j -> i < j) (ls : List Nat) (j : Nat) (t : Nat -> α)
    (hc : Closed pr J [] (ls ++ [j])) : memo pr F J g (ls ++ [j]) t j = uJ d pr F J g j := by
  refine memo_ok d pr F J g hpr (ls ++ [j]) [] t hc (fun i h => nomatch h) j (Or.inr ?_)
  exact mem_app_last ls j

end

end Found.Pnp758

#print axioms Found.Pnp758.eq_of_beq'
#print axioms Found.Pnp758.updA_same
#print axioms Found.Pnp758.updA_other
#print axioms Found.Pnp758.valJ_ok
#print axioms Found.Pnp758.memo_ok
#print axioms Found.Pnp758.memo_last
#print axioms Found.Pnp758.mem_app_last
