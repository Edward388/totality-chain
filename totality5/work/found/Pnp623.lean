/-
  T330 piece 623. found/Pnp623 -- the search loop on assignments with a binary accumulator
  (route W, algorithmic side: the loop whose steps are computed on cell codes in the next pieces).

  stepC is Pnp607.stepS with the accumulator in binary: where stepS adds 2^(free rho n) to a,
  stepC applies Pnp611.addP (free rho n). Reading the accumulator commutes with the steps
  (stepC_map, iterC_map), so the binary loop from the empty accumulator and the single entry
  (t, rho) returns the count of the search in binary after nd steps, at most twice the leaves
  (runC_count).
    * stepC, iterC, rdA;
    * stepC_map, iterC_map, runC_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp611
import found.Pnp607

namespace Found.Pnp623

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (free uns firstOpen lv)
open Found.Pnp335 (count)
open Found.Pnp607 (Asg kids stepS iterS nd iter_nd nd_lv)
open Found.Pnp611 (val addP val_addP)

def stepC (F : CNF) (n : Nat) (a : List Bool) : List (Nat × Asg) -> List Bool × List (Nat × Asg)
  | [] => (a, [])
  | (0, _) :: S => (a, S)
  | (t + 1, rho) :: S => match firstOpen rho F with
    | none => (addP (free rho n) a, S)
    | some C => (a, kids t rho (uns rho C) ++ S)

def iterC (F : CNF) (n : Nat) : Nat -> List Bool × List (Nat × Asg) -> List Bool × List (Nat × Asg)
  | 0, x => x
  | m + 1, x => stepC F n (iterC F n m x).1 (iterC F n m x).2

def rdA (x : List Bool × List (Nat × Asg)) : Nat × List (Nat × Asg) := (val x.1, x.2)

theorem stepC_map (F : CNF) (n : Nat) (a : List Bool) : forall S : List (Nat × Asg),
    rdA (stepC F n a S) = stepS F n (val a) S
  | [] => rfl
  | (0, _) :: _ => rfl
  | (t + 1, rho) :: S => by
    show rdA (match firstOpen rho F with
      | none => (addP (free rho n) a, S)
      | some C => (a, kids t rho (uns rho C) ++ S)) =
      (match firstOpen rho F with
      | none => (val a + 2 ^ free rho n, S)
      | some C => (val a, kids t rho (uns rho C) ++ S))
    cases firstOpen rho F with
    | none =>
      show (val (addP (free rho n) a), S) = (val a + 2 ^ free rho n, S)
      rw [val_addP]
    | some C => rfl

theorem iterC_map (F : CNF) (n : Nat) (x : List Bool × List (Nat × Asg)) :
    forall m : Nat, rdA (iterC F n m x) = iterS F n m (rdA x)
  | 0 => rfl
  | m + 1 => by
    show rdA (stepC F n (iterC F n m x).1 (iterC F n m x).2) =
      stepS F n (iterS F n m (rdA x)).1 (iterS F n m (rdA x)).2
    rw [← iterC_map F n x m]
    exact stepC_map F n _ _

/-- The binary loop returns the count in binary after nd steps, at most twice the leaves. -/
theorem runC_count (F : CNF) (n t : Nat) (rho : Asg) :
    val (iterC F n (nd F t rho) ([], [(t, rho)])).1 = count F n t rho /\
    (iterC F n (nd F t rho) ([], [(t, rho)])).2 = [] /\
    nd F t rho + 1 <= 2 * lv F t rho := by
  have e := iterC_map F n ([], [(t, rho)]) (nd F t rho)
  have e2 : rdA ([], [(t, rho)]) = (0, (t, rho) :: []) := rfl
  rw [e2, iter_nd F n t rho 0 []] at e
  refine ⟨(congrArg Prod.fst e).trans (Nat.zero_add _), congrArg Prod.snd e, nd_lv F t rho⟩

end Found.Pnp623

#print axioms Found.Pnp623.stepC_map
#print axioms Found.Pnp623.iterC_map
#print axioms Found.Pnp623.runC_count
