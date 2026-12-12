/-
  T330 piece 608. found/Pnp608 -- the base of the counting algorithm as loops (route W,
  algorithmic side: running time of the branching search at the leaves of the depth reduction).

  The base count Pnp522.cntN on a CNF is one search loop (Pnp607) from the empty assignment with
  fuel n + 1; on a DNF it is the difference of two loops. loopN counts the steps of these loops;
  the loops return the counts (loop_cnf, loop_dnf) and loopN <= 2 * costN (loopN_le), so the
  number of loop steps at the leaves is at most twice the work bounded in Pnp603 and Pnp606.
    * loopN; loop_cnf, loop_dnf, loopN_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp607
import found.Pnp526
import lib.Semi

namespace Found.Pnp608

open Found.RootComp (Clause CNF)
open Found.Pnp327 (lv)
open Found.Pnp335 (count)
open Found.Pnp337 (DNF negD)
open Found.Pnp383 (LC)
open Found.Pnp521 (nrmF)
open Found.Pnp522 (cntN)
open Found.Pnp526 (costN)
open Found.Pnp607 (Asg iterS nd iter_nd nd_lv)

/-- The number of loop steps of the base count. -/
def loopN (n : Nat) (R : CNF) : LC -> Nat
  | .cnf C => nd (nrmF (R ++ C)) (n + 1) (fun _ => none)
  | .dnf D => nd (nrmF R) (n + 1) (fun _ => none) + nd (nrmF (R ++ negD D)) (n + 1) (fun _ => none)
  | .orL _ => 0
  | .andL _ => 0

theorem run0 (F : CNF) (n : Nat) :
    iterS F n (nd F (n + 1) (fun _ => none)) (0, [(n + 1, fun _ => none)]) = (count F n (n + 1) (fun _ => none), []) := by
  have h := iter_nd F n (n + 1) (fun _ => none) 0 []
  rw [Nat.zero_add] at h
  exact h

theorem loop_cnf (n : Nat) (R C : CNF) :
    iterS (nrmF (R ++ C)) n (loopN n R (.cnf C)) (0, [(n + 1, fun _ => none)]) = (cntN n R (.cnf C), []) :=
  run0 (nrmF (R ++ C)) n

theorem loop_dnf (n : Nat) (R : CNF) (D : DNF) :
    cntN n R (.dnf D) =
      (iterS (nrmF R) n (nd (nrmF R) (n + 1) (fun _ => none)) (0, [(n + 1, fun _ => none)])).1 -
      (iterS (nrmF (R ++ negD D)) n (nd (nrmF (R ++ negD D)) (n + 1) (fun _ => none)) (0, [(n + 1, fun _ => none)])).1 := by
  rw [run0, run0]
  rfl

theorem r5 (x y X Y : Nat) (h1 : x + 1 <= 2 * X) (h2 : y + 1 <= 2 * Y) : x + y <= 2 * (X + Y) := by
  have e1 : x + y + 1 + 1 = (x + 1) + (y + 1) := by lib_nat
  have e2 : 2 * (X + Y) = 2 * X + 2 * Y := by lib_nat
  rw [e2]
  have h3 : x + y + 1 + 1 <= 2 * X + 2 * Y := by
    rw [e1]
    exact Nat.add_le_add h1 h2
  exact Nat.le_of_succ_le (Nat.le_of_succ_le h3)

/-- The loop steps of the base are at most twice its leaves. -/
theorem loopN_le (n : Nat) (R : CNF) : forall f : LC, loopN n R f <= 2 * costN n R f
  | .cnf C => Nat.le_of_succ_le (nd_lv (nrmF (R ++ C)) (n + 1) (fun _ => none))
  | .dnf D => r5 _ _ _ _ (nd_lv (nrmF R) (n + 1) (fun _ => none))
      (nd_lv (nrmF (R ++ negD D)) (n + 1) (fun _ => none))
  | .orL _ => Nat.zero_le _
  | .andL _ => Nat.zero_le _

end Found.Pnp608

#print axioms Found.Pnp608.run0
#print axioms Found.Pnp608.loop_cnf
#print axioms Found.Pnp608.loop_dnf
#print axioms Found.Pnp608.r5
#print axioms Found.Pnp608.loopN_le
