/-
  T330 piece 378. found/Pnp378 -- under a good restriction a DNF becomes a narrow CNF and a CNF a
  narrow DNF (route W, algorithmic side: forty-first piece toward satisfiability of bounded-depth
  circuits).

  If the canonical tree of D under rho has height below s, then on every assignment consistent
  with rho, D equals the CNF negating the 0-paths of that tree, whose clauses have fewer than s
  literals (dnf_to_cnf, Pnp339.ct_eval and Pnp375). Dually, a CNF C is the negation of the DNF
  negD C (eval_negC); if its canonical tree under rho has height below s, then C equals the DNF of
  the 0-paths of that tree, with terms of fewer than s literals (cnf_to_dnf). This is the step that
  merges two layers of a bounded-depth circuit after a good restriction (Pnp377).
    * term_negT, eval_negC;
    * dnf_to_cnf, cnf_width, cnf_to_dnf, dnf_width.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp377

namespace Found.Pnp378

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (Term DNF evalTerm evalDNF negL negT negD lit_negL cnf_negD not_not' len_negT)
open Found.Pnp339 (DT evalDT ct ct_eval)
open Found.Pnp340 (ht)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (pathsT paths_false paths_width cnf_of_dt)

theorem term_negT (a : Nat -> Bool) : forall c : Clause, evalTerm a (negT c) = !evalClause a c
  | [] => rfl
  | l :: c => by
    show (evalLit a (negL l) && evalTerm a (negT c)) = !(evalLit a l || evalClause a c)
    rw [lit_negL, term_negT a c]
    cases evalLit a l <;> cases evalClause a c <;> rfl

/-- A CNF is the negation of the DNF of its negated clauses. -/
theorem eval_negC (a : Nat -> Bool) : forall C : CNF, evalDNF a (negD C) = !evalCNF a C
  | [] => rfl
  | c :: C => by
    show (evalTerm a (negT c) || evalDNF a (negD C)) = !(evalClause a c && evalCNF a C)
    rw [term_negT, eval_negC a C]
    cases evalClause a c <;> cases evalCNF a C <;> rfl

/-- Under rho, D equals the CNF of the 0-paths of its canonical tree. -/
theorem dnf_to_cnf (a : Nat -> Bool) (D : DNF) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    evalCNF a (negD (pathsT false (ct D rho))) = evalDNF a D := by
  rw [cnf_of_dt, ct_eval a D rho hc]

theorem cnf_width (D : DNF) (rho : Nat -> Option Bool) (s : Nat) (hs : ht (ct D rho) < s) :
    forall c, c ∈ negD (pathsT false (ct D rho)) -> c.length < s := by
  intro c hc
  obtain ⟨t, ht', e⟩ := mem_map_inv negT _ c hc
  rw [e, len_negT]
  exact Nat.lt_of_le_of_lt (paths_width false _ t ht') hs

/-- Under rho, a CNF C equals the DNF of the 0-paths of the canonical tree of negD C. -/
theorem cnf_to_dnf (a : Nat -> Bool) (C : CNF) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    evalDNF a (pathsT false (ct (negD C) rho)) = evalCNF a C := by
  rw [paths_false, ct_eval a (negD C) rho hc, eval_negC, not_not']

theorem dnf_width (C : CNF) (rho : Nat -> Option Bool) (s : Nat) (hs : ht (ct (negD C) rho) < s) :
    forall t, t ∈ pathsT false (ct (negD C) rho) -> t.length < s :=
  fun t ht' => Nat.lt_of_le_of_lt (paths_width false _ t ht') hs

end Found.Pnp378

#print axioms Found.Pnp378.term_negT
#print axioms Found.Pnp378.eval_negC
#print axioms Found.Pnp378.dnf_to_cnf
#print axioms Found.Pnp378.cnf_width
#print axioms Found.Pnp378.cnf_to_dnf
#print axioms Found.Pnp378.dnf_width
