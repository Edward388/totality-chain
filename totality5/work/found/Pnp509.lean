/-
  T330 piece 509. found/Pnp509 -- the work of the counting algorithm with the fast base (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the running time is the
  number of base calls times the size of the trees counted at the base).

  costF counts the work of cntFast at the base: the number of nodes of the sequence tree that the
  base count walks (one call of Pnp422.dtCnt per node), summed over all base calls. calls counts
  the base calls. If every base tree has height at most H (BaseH), then
      costF <= calls * 2^(H+1)                                     (cost_le),
  by Pnp422.nodes_le at the base and a sum bound at each level (sum_le, sum_mul).
    * costF, calls, BaseH, sum_le, sum_mul, cost_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp508
import found.Pnp98
import found.Pnp115

namespace Found.Pnp509

open Found.Pnp339 (DT)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp422 (nodes ht nodes_le)
open Found.Pnp426 (seqT)
open Found.Pnp461 (pre)
open Found.Pnp472 (grp)
open Found.Pnp478 (sumL)
open Found.Pnp491 (NX)
open Found.Pnp506 (leafF)
open Found.Pnp508 (none0)

/-- The base work: nodes of the base trees, summed over the base calls. -/
def costF (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, _ => nodes (seqT (leafF f) (lvD f) none0)
  | t + 1, b, f, n => sumL (fun x => costF k D U t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (U n))

/-- The number of base calls. -/
def calls (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, _, _ => 1
  | t + 1, b, f, n => sumL (fun x => calls k D U t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (U n))

/-- Every base tree has height at most H. -/
def BaseH (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) (H : Nat) : Nat -> Bool -> LC -> Nat -> Prop
  | 0, _, f, _ => ht (seqT (leafF f) (lvD f) none0) <= H
  | t + 1, b, f, n => forall x, x ∈ grp k (lvD (pre (t + 2) b f)) (D n) (U n) ->
      BaseH k D U H t b (NX k t b f x) (stars x.1.1)

theorem sum_le {α : Type} (f g : α -> Nat) : forall X : List α, (forall x, x ∈ X -> f x <= g x) ->
    sumL f X <= sumL g X
  | [], _ => Nat.le_refl 0
  | x :: X, h => Nat.add_le_add (h x (List.Mem.head X)) (sum_le f g X (fun y hy => h y (List.Mem.tail x hy)))

theorem sum_mul {α : Type} (f : α -> Nat) (c : Nat) : forall X : List α,
    sumL (fun x => f x * c) X = sumL f X * c
  | [] => (Nat.zero_mul c).symm
  | x :: X => by
    show f x * c + sumL (fun x => f x * c) X = (f x + sumL f X) * c
    rw [sum_mul f c X, Found.Pnp98.add_mul']

/-- The base work is at most the number of base calls times 2^(H+1). -/
theorem cost_le (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) (H : Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), BaseH k D U H t b f n ->
      costF k D U t b f n <= calls k D U t b f n * 2 ^ (H + 1)
  | 0, _, f, _, h => by
    show nodes (seqT (leafF f) (lvD f) none0) <= 1 * 2 ^ (H + 1)
    rw [Found.Pnp115.one_mul']
    exact Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (nodes_le _) (Found.Pnp422.pow2_mono _ _ (Nat.succ_le_succ h)))
  | t + 1, b, f, n, h => by
    show sumL (fun x => costF k D U t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (U n)) <=
      sumL (fun x => calls k D U t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (U n)) * 2 ^ (H + 1)
    rw [← sum_mul]
    exact sum_le _ _ _ (fun x hx => cost_le k D U H t b (NX k t b f x) (stars x.1.1) (h x hx))

end Found.Pnp509

#print axioms Found.Pnp509.sum_le
#print axioms Found.Pnp509.sum_mul
#print axioms Found.Pnp509.cost_le
