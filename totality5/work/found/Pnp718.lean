/-
  T330 piece 718. found/Pnp718 -- what one universal branch of the segregator check reads (route
  (a)-2, step (vi): the cost of recomputing a node from the guesses on J).

  readJ lists the guessed nodes that the recomputation compJ (Pnp716) of node j consults: j itself if
  it lies in J, otherwise the guessed nodes read by its predecessors. The recomputation depends on the
  guesses only there (compJ_dep), and the number of rule applications it makes is callsJ (no rule is
  applied at a node of J). So a branch of the alternating check that verifies node j reads
  |readJ| guessed block outputs and applies callsJ block maps; for a segregator both are o(T / b).
    * catL, readJ, callsJ; mem_cat, compJ_dep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp716
import found.Pnp714

namespace Found.Pnp718

open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp687 (mem_app_inv)
open Found.Pnp714 (mem_l mem_r)

/-- Concatenation of f i over a list. -/
def catL (f : Nat -> List Nat) : List Nat -> List Nat
  | [] => []
  | i :: is => f i ++ catL f is

/-- The guessed nodes read when recomputing node j with fuel n. -/
def readJ (pr : Nat -> List Nat) (J : Nat -> Bool) : Nat -> Nat -> List Nat
  | 0, _ => []
  | n + 1, j => match J j with
    | true => [j]
    | false => catL (readJ pr J n) (pr j)

/-- The rule applications made when recomputing node j with fuel n. -/
def callsJ (pr : Nat -> List Nat) (J : Nat -> Bool) : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, j => match J j with
    | true => 0
    | false => 1 + (pr j).foldr (fun i s => callsJ pr J n i + s) 0

theorem mem_cat (f : Nat -> List Nat) (x : Nat) : forall (is : List Nat) (i : Nat), i ∈ is -> x ∈ f i -> x ∈ catL f is
  | [], _, h, _ => nomatch h
  | i' :: is, i, h, hx => by
    cases h with
    | head => exact mem_l _ _ hx
    | tail _ h' => exact mem_r _ _ (mem_cat f x is i h' hx)

/-- The recomputation of node j depends only on the guesses it reads. -/
theorem compJ_dep {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool)
    (g g' : Nat -> α) : forall n j, (forall i, i ∈ readJ pr J n j -> g i = g' i) ->
      compJ d pr F J g n j = compJ d pr F J g' n j
  | 0, _, _ => rfl
  | n + 1, j, h => by
    show (match J j with
      | true => g j
      | false => F j (look (compJ d pr F J g n) (pr j))) =
      (match J j with
      | true => g' j
      | false => F j (look (compJ d pr F J g' n) (pr j)))
    cases e : J j with
    | true =>
      show g j = g' j
      exact h j (by show j ∈ readJ pr J (n + 1) j; show j ∈ (match J j with
        | true => [j]
        | false => catL (readJ pr J n) (pr j)); rw [e]; exact List.Mem.head _)
    | false =>
      show F j _ = F j _
      refine congrArg (F j) (look_congr _ _ (pr j) (fun i hi => compJ_dep d pr F J g g' n i (fun x hx => h x ?_)))
      show x ∈ (match J j with
        | true => [j]
        | false => catL (readJ pr J n) (pr j))
      rw [e]
      exact mem_cat _ x (pr j) i hi hx

end Found.Pnp718

#print axioms Found.Pnp718.mem_cat
#print axioms Found.Pnp718.compJ_dep
