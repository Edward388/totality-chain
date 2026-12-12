/-
  T330 piece 610. found/Pnp610 -- the search loop on trails (route W, algorithmic side: the state
  of the loop as finite data).

  A trail is a list of (variable, value) pairs; lk reads it as a partial assignment, the first
  pair for a variable winning, so lk ((v, b) :: tr) is upd (lk tr) v b by definition. The loop
  stepT on stacks of (fuel, trail) pairs pushes (v, b) onto the trail where Pnp607.stepS updates
  the assignment; reading the trails commutes with the step (stepT_map) and with any number of
  steps (iterT_map). Hence the trail loop started from the empty trail returns the count of the
  search in nd steps (runT_count), with no function-valued state.
    * Trail, lk, kidsT, stepT, iterT, rd, rdS;
    * map_app', kids_map, stepT_map, iterT_map, runT_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp607

namespace Found.Pnp610

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (upd free uns firstOpen lv)
open Found.Pnp335 (count)
open Found.Pnp607 (Asg kids stepS iterS nd iter_nd nd_lv)

abbrev Trail := List (Nat × Bool)

def lk : Trail -> Asg
  | [] => fun _ => none
  | p :: tr => upd (lk tr) p.1 p.2

def kidsT (t : Nat) (tr : Trail) : Clause -> List (Nat × Trail)
  | [] => []
  | l :: ls => (t, (l.2, l.1) :: tr) :: kidsT t ((l.2, !l.1) :: tr) ls

def stepT (F : CNF) (n : Nat) (a : Nat) : List (Nat × Trail) -> Nat × List (Nat × Trail)
  | [] => (a, [])
  | (0, _) :: S => (a, S)
  | (t + 1, tr) :: S => match firstOpen (lk tr) F with
    | none => (a + 2 ^ free (lk tr) n, S)
    | some C => (a, kidsT t tr (uns (lk tr) C) ++ S)

def iterT (F : CNF) (n : Nat) : Nat -> Nat × List (Nat × Trail) -> Nat × List (Nat × Trail)
  | 0, x => x
  | m + 1, x => stepT F n (iterT F n m x).1 (iterT F n m x).2

def rd (p : Nat × Trail) : Nat × Asg := (p.1, lk p.2)

def rdS (x : Nat × List (Nat × Trail)) : Nat × List (Nat × Asg) := (x.1, x.2.map rd)

theorem map_app' {α β : Type} (f : α -> β) (B : List α) : forall A : List α, (A ++ B).map f = A.map f ++ B.map f
  | [] => rfl
  | a :: A => congrArg (List.cons (f a)) (map_app' f B A)

theorem kids_map (t : Nat) : forall (ls : Clause) (tr : Trail), (kidsT t tr ls).map rd = kids t (lk tr) ls
  | [], _ => rfl
  | l :: ls, tr => congrArg (List.cons (t, upd (lk tr) l.2 l.1)) (kids_map t ls ((l.2, !l.1) :: tr))

/-- Reading the trails commutes with one step. -/
theorem stepT_map (F : CNF) (n a : Nat) : forall S : List (Nat × Trail),
    rdS (stepT F n a S) = stepS F n a (S.map rd)
  | [] => rfl
  | (0, _) :: _ => rfl
  | (t + 1, tr) :: S => by
    show rdS (match firstOpen (lk tr) F with
      | none => (a + 2 ^ free (lk tr) n, S)
      | some C => (a, kidsT t tr (uns (lk tr) C) ++ S)) =
      (match firstOpen (lk tr) F with
      | none => (a + 2 ^ free (lk tr) n, S.map rd)
      | some C => (a, kids t (lk tr) (uns (lk tr) C) ++ S.map rd))
    cases firstOpen (lk tr) F with
    | none => rfl
    | some C =>
      show (a, (kidsT t tr (uns (lk tr) C) ++ S).map rd) = (a, kids t (lk tr) (uns (lk tr) C) ++ S.map rd)
      rw [map_app', kids_map]

theorem iterT_map (F : CNF) (n : Nat) (x : Nat × List (Nat × Trail)) :
    forall m : Nat, rdS (iterT F n m x) = iterS F n m (rdS x)
  | 0 => rfl
  | m + 1 => by
    show rdS (stepT F n (iterT F n m x).1 (iterT F n m x).2) =
      stepS F n (iterS F n m (rdS x)).1 (iterS F n m (rdS x)).2
    rw [← iterT_map F n x m]
    exact stepT_map F n _ _

/-- The trail loop from the empty trail returns the count in nd steps. -/
theorem runT_count (F : CNF) (n t : Nat) :
    (iterT F n (nd F t (lk [])) (0, [(t, [])])).1 = count F n t (lk []) /\
    (iterT F n (nd F t (lk [])) (0, [(t, [])])).2 = [] /\
    nd F t (lk []) + 1 <= 2 * lv F t (lk []) := by
  have h := iter_nd F n t (lk []) 0 []
  rw [Nat.zero_add] at h
  have e := iterT_map F n (0, [(t, [])]) (nd F t (lk []))
  have e2 : rdS (0, [(t, [])]) = (0, [(t, lk [])]) := rfl
  rw [e2, h] at e
  refine ⟨congrArg Prod.fst e, ?_, nd_lv F t (lk [])⟩
  have e3 : List.map rd (iterT F n (nd F t (lk [])) (0, [(t, [])])).2 = [] := congrArg Prod.snd e
  revert e3
  generalize (iterT F n (nd F t (lk [])) (0, [(t, [])])).2 = L
  intro e3
  cases L with
  | nil => rfl
  | cons p S =>
    have e4 : rd p :: List.map rd S = [] := e3
    exact nomatch e4

end Found.Pnp610

#print axioms Found.Pnp610.map_app'
#print axioms Found.Pnp610.kids_map
#print axioms Found.Pnp610.stepT_map
#print axioms Found.Pnp610.iterT_map
#print axioms Found.Pnp610.runT_count
