/-
  T330 piece 510. found/Pnp510 -- the number of base calls of the counting algorithm (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the recursion tree has at
  most G children per node when every level has at most G choices).

  GrpG k D U G t b f n says that at this call and at every recursive call the list of choices has at
  most G members. Then the number of base calls is at most G^t (calls_le), so by Pnp509.cost_le the
  base work is at most G^t * 2^(H+1) when every base tree has height at most H (work_le).
    * GrpG, sum_le_len, calls_le, work_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp509
import found.Pnp500

namespace Found.Pnp510

open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp461 (pre)
open Found.Pnp472 (grp)
open Found.Pnp478 (sumL)
open Found.Pnp491 (NX)
open Found.Pnp509 (costF calls BaseH sum_le cost_le)

/-- At every call the list of choices has at most G members. -/
def GrpG (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) (G : Nat) : Nat -> Bool -> LC -> Nat -> Prop
  | 0, _, _, _ => True
  | t + 1, b, f, n => (grp k (lvD (pre (t + 2) b f)) (D n) (U n)).length <= G /\
      forall x, x ∈ grp k (lvD (pre (t + 2) b f)) (D n) (U n) -> GrpG k D U G t b (NX k t b f x) (stars x.1.1)

theorem sum_le_len {α : Type} (f : α -> Nat) (c : Nat) : forall X : List α, (forall x, x ∈ X -> f x <= c) ->
    sumL f X <= X.length * c
  | [], _ => Nat.le_of_eq (Nat.zero_mul c).symm
  | x :: X, h => by
    show f x + sumL f X <= (X.length + 1) * c
    rw [Found.Pnp98.add_mul', Found.Pnp115.one_mul', Nat.add_comm (X.length * c) c]
    exact Nat.add_le_add (h x (List.Mem.head X)) (sum_le_len f c X (fun y hy => h y (List.Mem.tail x hy)))

theorem calls_le (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) (G : Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), GrpG k D U G t b f n -> calls k D U t b f n <= G ^ t
  | 0, _, _, _, _ => Nat.le_refl 1
  | t + 1, b, f, n, h => by
    show sumL (fun x => calls k D U t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (U n)) <=
      G ^ t * G
    exact Nat.le_trans
      (sum_le_len _ (G ^ t) _ (fun x hx => calls_le k D U G t b (NX k t b f x) (stars x.1.1) (h.2 x hx)))
      (Nat.le_trans (Found.Pnp500.mul_mono _ _ h.1 _) (Nat.le_of_eq (Nat.mul_comm G (G ^ t))))

/-- The base work is at most G^t * 2^(H+1). -/
theorem work_le (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) (G H t : Nat) (b : Bool) (f : LC) (n : Nat)
    (hG : GrpG k D U G t b f n) (hH : BaseH k D U H t b f n) :
    costF k D U t b f n <= G ^ t * 2 ^ (H + 1) :=
  Nat.le_trans (cost_le k D U H t b f n hH) (Found.Pnp500.mul_mono _ _ (calls_le k D U G t b f n hG) _)

end Found.Pnp510

#print axioms Found.Pnp510.sum_le_len
#print axioms Found.Pnp510.calls_le
#print axioms Found.Pnp510.work_le
