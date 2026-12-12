/-
  T330 piece 678. found/Pnp678 -- the edge classes partition the edges, so a smallest class has at
  most a 1/l share (route (a)-2, step (v-b): the counting half of Valiant's depth reduction).

  An edge is a pair of labels; cntE i E counts the edges of E of class i (fdN, Pnp677). If every
  edge has a class below l, the counts of the classes 0, ..., l - 1 add up to the number of edges
  (sum_cnt), so for l >= 1 the class m = argm of the counts has l * cntE m E <= |E| (small_class).
  Removing the edges of class m and deleting position m from every label (Pnp675.del_lt) leaves a
  graph whose labels have length l - 1.
    * ind, isC, cntE; beq_self, ex4, sum_nil, sum_congr, sumF_add, sum_zero, sum_ind, sum_cnt, small_class.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp677

namespace Found.Pnp678

open Found.Pnp677 (fdN sumF argm min_avg)

/-- 1 at i = j, 0 elsewhere. -/
def ind (j i : Nat) : Nat := match Nat.beq j i with
  | true => 1
  | false => 0

/-- The edge e has class i. -/
def isC (i : Nat) (e : List Bool × List Bool) : Nat := match fdN e.1 e.2 with
  | none => 0
  | some j => ind j i

/-- The number of edges of class i. -/
def cntE (i : Nat) : List (List Bool × List Bool) -> Nat
  | [] => 0
  | e :: E => isC i e + cntE i E

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem ex4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, <- Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, <- Nat.add_assoc]

theorem sum_nil : forall l, sumF (fun i => cntE i []) l = 0
  | 0 => rfl
  | l + 1 => by
    show sumF (fun i => cntE i []) l + 0 = 0
    rw [sum_nil l]

theorem sum_congr {f g : Nat -> Nat} : forall l, (forall i, f i = g i) -> sumF f l = sumF g l
  | 0, _ => rfl
  | l + 1, h => by
    show sumF f l + f l = sumF g l + g l
    rw [sum_congr l h, h l]

theorem sumF_add (f g : Nat -> Nat) : forall l, sumF (fun i => f i + g i) l = sumF f l + sumF g l
  | 0 => rfl
  | l + 1 => by
    show sumF (fun i => f i + g i) l + (f l + g l) = (sumF f l + f l) + (sumF g l + g l)
    rw [sumF_add f g l]
    exact ex4 _ _ _ _

theorem sum_zero (j : Nat) : forall l, l <= j -> sumF (ind j) l = 0
  | 0, _ => rfl
  | l + 1, h => by
    show sumF (ind j) l + ind j l = 0
    rw [sum_zero j l (Nat.le_of_succ_le h)]
    show 0 + (match Nat.beq j l with
      | true => 1
      | false => 0) = 0
    cases e : Nat.beq j l with
    | false => rfl
    | true =>
      have q : j = l := Found.Pnp677.beq_eq j l e
      rw [q] at h
      exact absurd h (Nat.not_succ_le_self l)

theorem sum_ind (j : Nat) : forall l, j < l -> sumF (ind j) l = 1
  | 0, h => absurd h (Nat.not_lt_zero j)
  | l + 1, h => by
    show sumF (ind j) l + ind j l = 1
    cases e : Nat.beq j l with
    | true =>
      have q : j = l := Found.Pnp677.beq_eq j l e
      have h0 : sumF (ind j) l = 0 := sum_zero j l (Nat.le_of_eq q.symm)
      rw [h0]
      show 0 + (match Nat.beq j l with
        | true => 1
        | false => 0) = 1
      rw [e]
      rfl
    | false =>
      cases Nat.lt_or_ge j l with
      | inl hl =>
        rw [sum_ind j l hl]
        show 1 + (match Nat.beq j l with
          | true => 1
          | false => 0) = 1
        rw [e]
        rfl
      | inr hl =>
        have q : j = l := Nat.le_antisymm (Nat.le_of_lt_succ h) hl
        rw [q, beq_self l] at e
        exact Bool.noConfusion e

theorem sum_cnt (l : Nat) : forall E : List (List Bool × List Bool),
    (forall e, e ∈ E -> Exists fun j => j < l /\ fdN e.1 e.2 = some j) ->
    sumF (fun i => cntE i E) l = E.length
  | [], _ => sum_nil l
  | e :: E, h => by
    have ih := sum_cnt l E (fun e' he => h e' (List.Mem.tail e he))
    obtain ⟨j, hj, he⟩ := h e (List.Mem.head E)
    have hs : sumF (fun i => isC i e) l = 1 := by
      have q : sumF (fun i => isC i e) l = sumF (ind j) l := sum_congr l (fun i => by
        show (match fdN e.1 e.2 with
          | none => 0
          | some j => ind j i) = ind j i
        rw [he])
      rw [q]
      exact sum_ind j l hj
    show sumF (fun i => isC i e + cntE i E) l = E.length + 1
    rw [sumF_add, hs, ih, Nat.add_comm]

/-- Some class below l + 1 has at most a 1/(l + 1) share of the edges. -/
theorem small_class (l : Nat) (E : List (List Bool × List Bool))
    (h : forall e, e ∈ E -> Exists fun j => j < l + 1 /\ fdN e.1 e.2 = some j) :
    Exists fun m => m < l + 1 /\ (l + 1) * cntE m E <= E.length := by
  have q := min_avg (fun i => cntE i E) l
  refine ⟨argm (fun i => cntE i E) l, q.1, ?_⟩
  have r := q.2
  rw [sum_cnt (l + 1) E h] at r
  exact r

end Found.Pnp678

#print axioms Found.Pnp678.beq_self
#print axioms Found.Pnp678.ex4
#print axioms Found.Pnp678.sum_nil
#print axioms Found.Pnp678.sum_congr
#print axioms Found.Pnp678.sumF_add
#print axioms Found.Pnp678.sum_zero
#print axioms Found.Pnp678.sum_ind
#print axioms Found.Pnp678.sum_cnt
#print axioms Found.Pnp678.small_class
