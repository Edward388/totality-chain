/-
  T330 piece 478. found/Pnp478 -- counting over a partition (route W, algorithmic side: the
  satisfying assignments of a circuit are the sum of those of the regions, Impagliazzo, Matthews
  and Paturi 2012, the #SAT algorithm of Section 3).

  cntB P A counts the elements of A with P; sumL adds a function over a list. If every element a of
  A with P a lies in exactly one part x of a repetition-free list X of parts (R x a), then the counts
  of the parts add up to the count of P (part_sum).
    * cntB, sumL, bv;
    * sum_add, ind_zero, ind_one, part_sum.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp448

namespace Found.Pnp478

open Found.Pnp448 (DistL)

def bv : Bool -> Nat
  | true => 1
  | false => 0

def cntB {α : Type} (P : α -> Bool) : List α -> Nat
  | [] => 0
  | a :: A => bv (P a) + cntB P A

def sumL {α : Type} (f : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: X => f x + sumL f X

theorem sum_add {α : Type} (f g : α -> Nat) : forall X : List α,
    sumL (fun x => f x + g x) X = sumL f X + sumL g X
  | [] => rfl
  | x :: X => by
    show (f x + g x) + sumL (fun x => f x + g x) X = (f x + sumL f X) + (g x + sumL g X)
    rw [sum_add f g X, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (g x) (sumL f X)]

theorem ind_zero {α : Type} (R : α -> Bool) : forall X : List α, (forall y, y ∈ X -> R y = false) ->
    sumL (fun x => bv (R x)) X = 0
  | [], _ => rfl
  | x :: X, h => by
    show bv (R x) + sumL (fun x => bv (R x)) X = 0
    rw [h x (List.Mem.head _), ind_zero R X (fun y hy => h y (List.Mem.tail _ hy))]
    try rfl

theorem ind_one {α : Type} (R : α -> Bool) (x0 : α) (h0 : R x0 = true) : forall X : List α, DistL X -> x0 ∈ X ->
    (forall y, y ∈ X -> R y = true -> y = x0) -> sumL (fun x => bv (R x)) X = 1
  | [], _, hm, _ => nomatch hm
  | z :: X, hd, hm, hu => by
    have hd' : (forall b, b ∈ X -> b = z -> False) /\ DistL X := hd
    show bv (R z) + sumL (fun x => bv (R x)) X = 1
    cases e : R z with
    | true =>
      have ez : z = x0 := hu z (List.Mem.head _) e
      have r : sumL (fun x => bv (R x)) X = 0 := ind_zero R X (fun y hy => by
        cases ey : R y with
        | false => rfl
        | true =>
          have e1 : y = x0 := hu y (List.Mem.tail _ hy) ey
          exact False.elim (hd'.1 y hy (e1.trans ez.symm)))
      rw [r]
      try rfl
    | false =>
      have hm' : x0 ∈ X := by
        cases hm with
        | head => rw [h0] at e; cases e
        | tail _ h' => exact h'
      rw [ind_one R x0 h0 X hd'.2 hm' (fun y hy ey => hu y (List.Mem.tail _ hy) ey)]
      try rfl

/-- Counts over a partition add up. -/
theorem part_sum {α β : Type} (P : α -> Bool) (R : β -> α -> Bool) (X : List β) (hX : DistL X) :
    forall A : List α,
    (forall a, a ∈ A -> P a = true -> Exists fun x => x ∈ X /\ R x a = true) ->
    (forall a, a ∈ A -> P a = true -> forall x y, x ∈ X -> y ∈ X -> R x a = true -> R y a = true -> x = y) ->
    sumL (fun x => cntB (fun a => P a && R x a) A) X = cntB P A
  | [], _, _ => by
    show sumL (fun _ => 0) X = 0
    exact ind_zero (fun _ => false) X (fun _ _ => rfl)
  | a :: A, hex, hun => by
    have e : sumL (fun x => cntB (fun a => P a && R x a) (a :: A)) X =
        sumL (fun x => bv (P a && R x a) + cntB (fun a => P a && R x a) A) X := rfl
    rw [e, sum_add (fun x => bv (P a && R x a)) (fun x => cntB (fun a => P a && R x a) A) X,
      part_sum P R X hX A (fun b hb => hex b (List.Mem.tail _ hb)) (fun b hb => hun b (List.Mem.tail _ hb))]
    show sumL (fun x => bv (P a && R x a)) X + cntB P A = bv (P a) + cntB P A
    cases ep : P a with
    | false =>
      have z := ind_zero (fun x => P a && R x a) X (fun y _ => by
        show (P a && R y a) = false
        rw [ep]
        try rfl)
      have z' : sumL (fun x => bv (false && R x a)) X = 0 := by
        rw [ep] at z; exact z
      rw [z']
      try rfl
    | true =>
      obtain ⟨x0, hx0, hr0⟩ := hex a (List.Mem.head _) ep
      have o := ind_one (fun x => P a && R x a) x0 (by show (P a && R x0 a) = true; rw [ep, hr0]; try rfl) X hX hx0
        (fun y hy ey => by
          have ey' : R y a = true := by
            have ey2 : (P a && R y a) = true := ey
            rw [ep] at ey2
            exact ey2
          exact hun a (List.Mem.head _) ep y x0 hy hx0 ey' hr0)
      have o' : sumL (fun x => bv (true && R x a)) X = 1 := by
        rw [ep] at o; exact o
      rw [o']
      try rfl

end Found.Pnp478

#print axioms Found.Pnp478.sum_add
#print axioms Found.Pnp478.ind_zero
#print axioms Found.Pnp478.ind_one
#print axioms Found.Pnp478.part_sum
