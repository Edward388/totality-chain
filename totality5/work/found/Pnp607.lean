/-
  T330 piece 607. found/Pnp607 -- the branching search as an iterated step on a stack (route W,
  algorithmic side: the running time of the counting algorithm is the number of loop iterations
  times the cost of one step).

  The state of the loop is an accumulator and a stack of (fuel, partial assignment) pairs. One
  step pops the top: with no fuel it is dropped; if every clause is satisfied 2^(free) is added;
  otherwise the branches over the open literals of the first open clause are pushed (kids). nd
  counts the nodes of the search. Running nd F n t rho steps from (a, (t, rho) :: S) gives
  (a + count F n t rho, S) exactly (iter_nd), and the number of nodes is less than twice the
  number of leaves: nd + 1 <= 2 lv (nd_lv).
    * kids, stepS, iterS, ndW, nd;
    * iter_add, add_assoc', iter_kids, iter_nd, ndW_lv, nd_lv, run_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp335
import lib.Semi

namespace Found.Pnp607

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (upd free uns firstOpen lvW lv)
open Found.Pnp335 (cntW count)

abbrev Asg := Nat -> Option Bool

/-- The branches over the open literals l_1, l_2, ...: l_1 true; l_1 false and l_2 true; ... -/
def kids (t : Nat) (rho : Asg) : Clause -> List (Nat × Asg)
  | [] => []
  | l :: ls => (t, upd rho l.2 l.1) :: kids t (upd rho l.2 (!l.1)) ls

/-- One step of the search loop. -/
def stepS (F : CNF) (n : Nat) (a : Nat) : List (Nat × Asg) -> Nat × List (Nat × Asg)
  | [] => (a, [])
  | (0, _) :: S => (a, S)
  | (t + 1, rho) :: S => match firstOpen rho F with
    | none => (a + 2 ^ free rho n, S)
    | some C => (a, kids t rho (uns rho C) ++ S)

def iterS (F : CNF) (n : Nat) : Nat -> Nat × List (Nat × Asg) -> Nat × List (Nat × Asg)
  | 0, x => x
  | m + 1, x => stepS F n (iterS F n m x).1 (iterS F n m x).2

/-- Node counts of the search. -/
def ndW (c : Asg -> Nat) (rho : Asg) : Clause -> Nat
  | [] => 0
  | l :: ls => c (upd rho l.2 l.1) + ndW c (upd rho l.2 (!l.1)) ls

def nd (F : CNF) : Nat -> Asg -> Nat
  | 0, _ => 1
  | t + 1, rho => match firstOpen rho F with
    | none => 1
    | some C => 1 + ndW (nd F t) rho (uns rho C)

theorem iter_add (F : CNF) (n m : Nat) (x : Nat × List (Nat × Asg)) :
    forall j : Nat, iterS F n (m + j) x = iterS F n j (iterS F n m x)
  | 0 => rfl
  | j + 1 => by
    show stepS F n (iterS F n (m + j) x).1 (iterS F n (m + j) x).2 =
      stepS F n (iterS F n j (iterS F n m x)).1 (iterS F n j (iterS F n m x)).2
    rw [iter_add F n m x j]

theorem add_assoc' (a x : Nat) : forall y : Nat, a + x + y = a + (x + y)
  | 0 => rfl
  | y + 1 => congrArg Nat.succ (add_assoc' a x y)

theorem iter_kids (F : CNF) (n t : Nat)
    (ih : forall (rho : Asg) (a : Nat) (S : List (Nat × Asg)),
      iterS F n (nd F t rho) (a, (t, rho) :: S) = (a + count F n t rho, S)) :
    forall (ls : Clause) (rho : Asg) (a : Nat) (S : List (Nat × Asg)),
      iterS F n (ndW (nd F t) rho ls) (a, kids t rho ls ++ S) = (a + cntW (count F n t) rho ls, S)
  | [], _, _, _ => rfl
  | l :: ls, rho, a, S => by
    show iterS F n (nd F t (upd rho l.2 l.1) + ndW (nd F t) (upd rho l.2 (!l.1)) ls)
        (a, (t, upd rho l.2 l.1) :: (kids t (upd rho l.2 (!l.1)) ls ++ S)) =
      (a + (count F n t (upd rho l.2 l.1) + cntW (count F n t) (upd rho l.2 (!l.1)) ls), S)
    rw [iter_add, ih, iter_kids F n t ih ls, add_assoc']

/-- The loop computes the count exactly in nd steps. -/
theorem iter_nd (F : CNF) (n : Nat) : forall (t : Nat) (rho : Asg) (a : Nat) (S : List (Nat × Asg)),
    iterS F n (nd F t rho) (a, (t, rho) :: S) = (a + count F n t rho, S)
  | 0, _, _, _ => rfl
  | t + 1, rho, a, S => by
    cases e : firstOpen rho F with
    | none =>
      show iterS F n (match firstOpen rho F with
          | none => 1
          | some C => 1 + ndW (nd F t) rho (uns rho C)) (a, (t + 1, rho) :: S) =
        (a + (match firstOpen rho F with
          | none => 2 ^ free rho n
          | some C => cntW (count F n t) rho (uns rho C)), S)
      rw [e]
      show stepS F n a ((t + 1, rho) :: S) = _
      show (match firstOpen rho F with
        | none => (a + 2 ^ free rho n, S)
        | some C => (a, kids t rho (uns rho C) ++ S)) = _
      rw [e]
    | some C =>
      show iterS F n (match firstOpen rho F with
          | none => 1
          | some C => 1 + ndW (nd F t) rho (uns rho C)) (a, (t + 1, rho) :: S) =
        (a + (match firstOpen rho F with
          | none => 2 ^ free rho n
          | some C => cntW (count F n t) rho (uns rho C)), S)
      rw [e]
      show iterS F n (1 + ndW (nd F t) rho (uns rho C)) (a, (t + 1, rho) :: S) = _
      rw [iter_add]
      have h1 : iterS F n 1 (a, (t + 1, rho) :: S) = (a, kids t rho (uns rho C) ++ S) := by
        show (match firstOpen rho F with
          | none => (a + 2 ^ free rho n, S)
          | some C => (a, kids t rho (uns rho C) ++ S)) = _
        rw [e]
      rw [h1]
      exact iter_kids F n t (iter_nd F n t) (uns rho C) rho a S

theorem r3 (x y X Y : Nat) (h1 : x + 1 <= 2 * X) (h2 : y + 2 <= 2 * Y) : x + y + 2 <= 2 * (X + Y) := by
  have e1 : x + y + 2 + 1 = (x + 1) + (y + 2) := by lib_nat
  have e2 : 2 * (X + Y) = 2 * X + 2 * Y := by lib_nat
  rw [e2]
  have h3 : x + y + 2 + 1 <= 2 * X + 2 * Y := by
    rw [e1]
    exact Nat.add_le_add h1 h2
  exact Nat.le_of_succ_le h3

theorem ndW_lv (c' c : Asg -> Nat) (h : forall rho, c' rho + 1 <= 2 * c rho) :
    forall (ls : Clause) (rho : Asg), ndW c' rho ls + 2 <= 2 * lvW c rho ls
  | [], _ => Nat.le_refl 2
  | _ :: ls, _ => r3 _ _ _ _ (h _) (ndW_lv c' c h ls _)

theorem r4 (w : Nat) : 1 + w + 1 = w + 2 := by lib_nat

/-- The search has fewer than twice as many nodes as leaves. -/
theorem nd_lv (F : CNF) : forall (t : Nat) (rho : Asg), nd F t rho + 1 <= 2 * lv F t rho
  | 0, _ => Nat.le_refl 2
  | t + 1, rho => by
    show (match firstOpen rho F with
        | none => 1
        | some C => 1 + ndW (nd F t) rho (uns rho C)) + 1 <=
      2 * (match firstOpen rho F with
        | none => 1
        | some C => lvW (lv F t) rho (uns rho C))
    cases firstOpen rho F with
    | none => exact Nat.le_refl 2
    | some C =>
      show 1 + ndW (nd F t) rho (uns rho C) + 1 <= 2 * lvW (lv F t) rho (uns rho C)
      rw [r4]
      exact ndW_lv _ _ (nd_lv F t) _ rho

/-- The count is the accumulator after at most 2 lv - 1 steps of the loop. -/
theorem run_count (F : CNF) (n t : Nat) (rho : Asg) :
    Exists fun K => K + 1 <= 2 * lv F t rho /\ iterS F n K (0, [(t, rho)]) = (count F n t rho, []) := by
  refine ⟨nd F t rho, nd_lv F t rho, ?_⟩
  have h := iter_nd F n t rho 0 []
  rw [Nat.zero_add] at h
  exact h

end Found.Pnp607

#print axioms Found.Pnp607.iter_add
#print axioms Found.Pnp607.add_assoc'
#print axioms Found.Pnp607.iter_kids
#print axioms Found.Pnp607.iter_nd
#print axioms Found.Pnp607.r3
#print axioms Found.Pnp607.ndW_lv
#print axioms Found.Pnp607.r4
#print axioms Found.Pnp607.nd_lv
#print axioms Found.Pnp607.run_count
