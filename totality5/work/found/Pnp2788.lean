/-
  T330 piece 2788. found/Pnp2788 -- W53s attack (b5), step b5-2: dead gates drop out of a separating list.
  If every coefficient of a period-6 gate is 0 mod 6 on the inputs 0..m-1, its linear form is 0 mod 6 at every
  input (lsum_md0), so the gate has the constant value g.2 0 (gval_const). A constant gate shifts the count of every
  input by the same amount, so a separating list stays separating without it (sep_drop). With sep_pull (Pnp2786):
  grouping inputs so that the group sums of a gate vanish mod 6 and then dropping the gate removes it from the list.
    * lsum_md0, gval_const, cnt_cons_const, sep_drop.
  CIC dependence: none.
-/
import found.Pnp2786
import found.Pnp2661
namespace Found.Pnp2788
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)

theorem lsum_md0 (a : Nat -> Nat) (y : Nat -> Bool) : forall m, (forall j, j < m -> md 6 (a j) = 0) -> md 6 (lsum a y m) = 0
  | 0, _ => rfl
  | m + 1, h => by
    show md 6 (lsum a y m + cond (y m) (a m) 0) = 0
    rw [LibMod.md_add (hn := Found.Pnp2678.six_pos), lsum_md0 a y m (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases y m with
    | false => rfl
    | true =>
      show md 6 (0 + md 6 (a m)) = 0
      rw [h m (Nat.lt_succ_self m)]
      rfl

theorem gval_const (m : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (h : forall j, j < m -> md 6 (g.1 j) = 0)
    (y : Nat -> Bool) : g.2 (lsum g.1 y m) = g.2 0 := by
  rw [Found.Pnp2661.per_md 6 g.2 hp, lsum_md0 g.1 y m h]

theorem cnt_cons_const (m : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (h : forall j, j < m -> md 6 (g.1 j) = 0)
    (gs : List Gate) (y : Nat -> Bool) : cnt m y (g :: gs) = cond (g.2 0) 1 0 + cnt m y gs := by
  show cond (g.2 (lsum g.1 y m)) 1 0 + cnt m y gs = cond (g.2 0) 1 0 + cnt m y gs
  rw [gval_const m g hp h y]

/-- **A dead gate drops out of a separating list.** -/
theorem sep_drop (m : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (h : forall j, j < m -> md 6 (g.1 j) = 0)
    (gs : List Gate) (hs : Sep m (g :: gs)) : Sep m gs := by
  intro x y hx hy he
  apply hs x y hx hy
  rw [cnt_cons_const m g hp h gs x, cnt_cons_const m g hp h gs y, LibMod.md_add (hn := Found.Pnp2678.six_pos),
    he, <- LibMod.md_add (hn := Found.Pnp2678.six_pos)]

end Found.Pnp2788

#print axioms Found.Pnp2788.lsum_md0
#print axioms Found.Pnp2788.gval_const
#print axioms Found.Pnp2788.cnt_cons_const
#print axioms Found.Pnp2788.sep_drop
