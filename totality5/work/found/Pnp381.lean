/-
  T330 piece 381. found/Pnp381 -- one depth-reduction step: under a good restriction an AND of
  DNFs is one narrow CNF and an OR of CNFs is one narrow DNF (route W, algorithmic side:
  forty-fourth piece toward satisfiability of bounded-depth circuits).

  For a list Ds of DNFs and a restriction rho, cnfOf rho D is the CNF negating the 0-paths of the
  canonical tree of D under rho (Pnp378), and catC concatenates a list of CNFs. On every
  assignment consistent with rho, the AND of the DNFs of Ds (as a formula, Pnp380.fmD) equals the
  single CNF catC (Ds.map (cnfOf rho)) (and_dnf_step); when every canonical tree has height below
  s, every clause of that CNF has fewer than s literals (and_dnf_width). Dually, the OR of the CNFs
  of Cs equals the single DNF catD (Cs.map (dnfOf rho)) (or_cnf_step), with terms of fewer than s
  literals (or_cnf_width). With Pnp377 (a restriction good for the whole layer exists) this turns a
  depth-3 layer into a depth-2 formula of bottom fan-in below s.
    * cnfOf, dnfOf, catC, catD;
    * evalDNF_app, and_dnf_step, and_dnf_width, or_cnf_step, or_cnf_width.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp380

namespace Found.Pnp381

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (Term DNF evalTerm evalDNF negD)
open Found.Pnp339 (ct)
open Found.Pnp340 (ht)
open Found.Pnp375 (pathsT)
open Found.Pnp378 (dnf_to_cnf cnf_width cnf_to_dnf dnf_width)
open Found.Pnp87 (evalCNF_app)
open Found.Pnp104 (mem_app_or)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp132 (Fm ev evOr evAnd)
open Found.Pnp380 (fmD fmC ev_fmD ev_fmC)

/-- The narrow CNF of D under rho. -/
def cnfOf (rho : Nat -> Option Bool) (D : DNF) : CNF := negD (pathsT false (ct D rho))

/-- The narrow DNF of C under rho. -/
def dnfOf (rho : Nat -> Option Bool) (C : CNF) : DNF := pathsT false (ct (negD C) rho)

def catC : List CNF -> CNF
  | [] => []
  | C :: Cs => C ++ catC Cs

def catD : List DNF -> DNF
  | [] => []
  | D :: Ds => D ++ catD Ds

theorem evalDNF_app (a : Nat -> Bool) : forall F G : DNF, evalDNF a (F ++ G) = (evalDNF a F || evalDNF a G)
  | [], _ => rfl
  | t :: F, G => by
    show (evalTerm a t || evalDNF a (F ++ G)) = ((evalTerm a t || evalDNF a F) || evalDNF a G)
    rw [evalDNF_app a F G]
    cases evalTerm a t <;> rfl

/-- Under rho, an AND of DNFs equals one CNF. -/
theorem and_dnf_step (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall Ds : List DNF, evAnd a (Ds.map fmD) = evalCNF a (catC (Ds.map (cnfOf rho)))
  | [] => rfl
  | D :: Ds => by
    show (ev a (fmD D) && evAnd a (Ds.map fmD)) = evalCNF a (cnfOf rho D ++ catC (Ds.map (cnfOf rho)))
    rw [evalCNF_app, ev_fmD, and_dnf_step a rho hc Ds]
    exact congrArg (fun b => b && evalCNF a (catC (Ds.map (cnfOf rho)))) (dnf_to_cnf a D rho hc).symm

/-- The clauses of that CNF have fewer than s literals when every canonical tree is short. -/
theorem and_dnf_width (rho : Nat -> Option Bool) (s : Nat) :
    forall Ds : List DNF, (forall D, D ∈ Ds -> ht (ct D rho) < s) ->
      forall c, c ∈ catC (Ds.map (cnfOf rho)) -> c.length < s
  | [], _, _, hm => nomatch hm
  | D :: Ds, h, c, hm => by
    cases mem_app_or c (cnfOf rho D) (catC (Ds.map (cnfOf rho))) hm with
    | inl h1 => exact cnf_width D rho s (h D (List.Mem.head Ds)) c h1
    | inr h2 => exact and_dnf_width rho s Ds (fun E hE => h E (List.Mem.tail D hE)) c h2

/-- Under rho, an OR of CNFs equals one DNF. -/
theorem or_cnf_step (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall Cs : List CNF, evOr a (Cs.map fmC) = evalDNF a (catD (Cs.map (dnfOf rho)))
  | [] => rfl
  | C :: Cs => by
    show (ev a (fmC C) || evOr a (Cs.map fmC)) = evalDNF a (dnfOf rho C ++ catD (Cs.map (dnfOf rho)))
    rw [evalDNF_app, ev_fmC, or_cnf_step a rho hc Cs]
    exact congrArg (fun b => b || evalDNF a (catD (Cs.map (dnfOf rho)))) (cnf_to_dnf a C rho hc).symm

/-- The terms of that DNF have fewer than s literals when every canonical tree is short. -/
theorem or_cnf_width (rho : Nat -> Option Bool) (s : Nat) :
    forall Cs : List CNF, (forall C, C ∈ Cs -> ht (ct (negD C) rho) < s) ->
      forall t, t ∈ catD (Cs.map (dnfOf rho)) -> t.length < s
  | [], _, _, hm => nomatch hm
  | C :: Cs, h, t, hm => by
    cases mem_app_or t (dnfOf rho C) (catD (Cs.map (dnfOf rho))) hm with
    | inl h1 => exact dnf_width C rho s (h C (List.Mem.head Cs)) t h1
    | inr h2 => exact or_cnf_width rho s Cs (fun E hE => h E (List.Mem.tail C hE)) t h2

end Found.Pnp381

#print axioms Found.Pnp381.evalDNF_app
#print axioms Found.Pnp381.and_dnf_step
#print axioms Found.Pnp381.and_dnf_width
#print axioms Found.Pnp381.or_cnf_step
#print axioms Found.Pnp381.or_cnf_width
