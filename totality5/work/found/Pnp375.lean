/-
  T330 piece 375. found/Pnp375 -- a decision tree of height h as a DNF and as a CNF of width h
  (route W, algorithmic side: thirty-eighth piece toward satisfiability of bounded-depth circuits;
  the step after the switching lemma that turns a width-w DNF, made shallow by a restriction, into a
  width-s CNF so that two layers of a bounded-depth circuit merge).

  pathsT c T is the DNF of the paths of T that end at a leaf with value c (each path written as the
  term of its answers). It computes [evalDT a T = c] (paths_eval), every term has at most ht T
  literals (paths_width), and the negation of the 0-paths is a CNF of width ht T computing T
  (cnf_of_dt).
    * eqBo, leafD, pathsT;
    * evalDNF_app, evalDNF_cons, paths_eval, paths_true, paths_false, paths_width, cnf_of_dt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp374

namespace Found.Pnp375

open Found.RootComp (Lit CNF evalLit evalCNF)
open Found.Pnp337 (Term DNF evalTerm evalDNF negD cnf_negD not_not')
open Found.Pnp339 (DT evalDT)
open Found.Pnp340 (ht mx le_mx_l le_mx_r)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp115 (mem_cons_cases)

/-- Boolean equality. -/
def eqBo : Bool -> Bool -> Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

/-- A leaf with value b, as a DNF for the value c. -/
def leafD : Bool -> Bool -> DNF
  | true, true => [[]]
  | true, false => []
  | false, true => []
  | false, false => [[]]

/-- The paths of T ending at a c-leaf, as terms. -/
def pathsT (c : Bool) : DT -> DNF
  | .leaf b => leafD b c
  | .node v l r => (pathsT c l).map (List.cons (false, v)) ++ (pathsT c r).map (List.cons (true, v))

theorem evalDNF_app (a : Nat -> Bool) : forall D1 D2 : DNF,
    evalDNF a (D1 ++ D2) = (evalDNF a D1 || evalDNF a D2)
  | [], D2 => by
    show evalDNF a D2 = (false || evalDNF a D2)
    cases evalDNF a D2 <;> rfl
  | t :: D1, D2 => by
    show (evalTerm a t || evalDNF a (D1 ++ D2)) = ((evalTerm a t || evalDNF a D1) || evalDNF a D2)
    rw [evalDNF_app a D1 D2]
    cases evalTerm a t <;> cases evalDNF a D1 <;> cases evalDNF a D2 <;> rfl

theorem evalDNF_cons (a : Nat -> Bool) (l : Lit) : forall D : DNF,
    evalDNF a (D.map (List.cons l)) = (evalLit a l && evalDNF a D)
  | [] => by
    show false = (evalLit a l && false)
    cases evalLit a l <;> rfl
  | t :: D => by
    show ((evalLit a l && evalTerm a t) || evalDNF a (D.map (List.cons l))) =
      (evalLit a l && (evalTerm a t || evalDNF a D))
    rw [evalDNF_cons a l D]
    cases evalLit a l <;> cases evalTerm a t <;> cases evalDNF a D <;> rfl

theorem paths_eval (a : Nat -> Bool) (c : Bool) : forall T : DT,
    evalDNF a (pathsT c T) = eqBo (evalDT a T) c
  | .leaf b => by
    cases b <;> cases c <;> rfl
  | .node v l r => by
    show evalDNF a ((pathsT c l).map (List.cons (false, v)) ++ (pathsT c r).map (List.cons (true, v)))
      = eqBo (match a v with
        | true => evalDT a r
        | false => evalDT a l) c
    rw [evalDNF_app, evalDNF_cons, evalDNF_cons, paths_eval a c l, paths_eval a c r]
    show ((!(a v)) && eqBo (evalDT a l) c || (a v && eqBo (evalDT a r) c)) = _
    cases a v with
    | true => cases eqBo (evalDT a r) c <;> rfl
    | false => cases eqBo (evalDT a l) c <;> rfl

theorem paths_true (a : Nat -> Bool) (T : DT) : evalDNF a (pathsT true T) = evalDT a T := by
  rw [paths_eval a true T]; cases evalDT a T <;> rfl

theorem paths_false (a : Nat -> Bool) (T : DT) : evalDNF a (pathsT false T) = !evalDT a T := by
  rw [paths_eval a false T]; cases evalDT a T <;> rfl

/-- Every path term has at most ht T literals. -/
theorem paths_width (c : Bool) : forall (T : DT) (t : Term), t ∈ pathsT c T -> t.length <= ht T
  | .leaf b, t, h => by
    cases b <;> cases c
    · cases mem_cons_cases h with
      | inl e => rw [e]; exact Nat.le_refl 0
      | inr h' => exact nomatch h'
    · exact nomatch h
    · exact nomatch h
    · cases mem_cons_cases h with
      | inl e => rw [e]; exact Nat.le_refl 0
      | inr h' => exact nomatch h'
  | .node v l r, t, h => by
    show t.length <= mx (ht l) (ht r) + 1
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h1
      rw [e]
      exact Nat.succ_le_succ (Nat.le_trans (paths_width c l t' ht') (le_mx_l _ _))
    | inr h2 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h2
      rw [e]
      exact Nat.succ_le_succ (Nat.le_trans (paths_width c r t' ht') (le_mx_r _ _))

/-- A decision tree is computed by the CNF negating its 0-paths. -/
theorem cnf_of_dt (a : Nat -> Bool) (T : DT) : evalCNF a (negD (pathsT false T)) = evalDT a T := by
  rw [cnf_negD, paths_false, not_not']

end Found.Pnp375

#print axioms Found.Pnp375.evalDNF_app
#print axioms Found.Pnp375.evalDNF_cons
#print axioms Found.Pnp375.paths_eval
#print axioms Found.Pnp375.paths_true
#print axioms Found.Pnp375.paths_false
#print axioms Found.Pnp375.paths_width
#print axioms Found.Pnp375.cnf_of_dt
