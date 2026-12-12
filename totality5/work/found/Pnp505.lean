/-
  T330 piece 505. found/Pnp505 -- a layered circuit depends only on the values of its leaf DNFs
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; on a leaf of the
  common canonical tree of the leaf DNFs the whole circuit is constant, which gives the fast base
  of the counting algorithm).

  The negation of a clause evaluates to the negated clause value (term_negT), so a CNF C has
  evalDNF (negD C) = not evalCNF C (dnf_negD'). If two assignments give every leaf DNF of f
  (lvD f, a CNF leaf C read as negD C) the same value, they give f the same value (evC_det).
    * DAgr, term_negT, dnf_negD', not_inj, cnf_det, evC_det, evO_det, evA_det.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp389

namespace Found.Pnp505

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp337 (Term DNF evalTerm evalDNF negT negL negD lit_negL or_not and_not not_not')
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp387 (lv_sub)

/-- The two assignments agree on every leaf DNF of f. -/
def DAgr (a a' : Nat -> Bool) (f : LC) : Prop := forall D, D ∈ lvD f -> evalDNF a D = evalDNF a' D

theorem term_negT (a : Nat -> Bool) : forall c : Clause, evalTerm a (negT c) = !evalClause a c
  | [] => rfl
  | l :: c => by
    show (evalLit a (negL l) && evalTerm a (negT c)) = !(evalLit a l || evalClause a c)
    rw [lit_negL, term_negT a c, and_not]

theorem dnf_negD' (a : Nat -> Bool) : forall C : CNF, evalDNF a (negD C) = !evalCNF a C
  | [] => rfl
  | c :: C => by
    show (evalTerm a (negT c) || evalDNF a (negD C)) = !(evalClause a c && evalCNF a C)
    rw [term_negT, dnf_negD' a C, or_not]

theorem not_inj (x y : Bool) (h : (!x) = !y) : x = y := by
  rw [← not_not' x, h, not_not']

theorem cnf_det (a a' : Nat -> Bool) (C : CNF) (h : evalDNF a (negD C) = evalDNF a' (negD C)) :
    evalCNF a C = evalCNF a' C := by
  rw [dnf_negD', dnf_negD'] at h
  exact not_inj _ _ h

mutual
theorem evC_det (a a' : Nat -> Bool) : forall f : LC, DAgr a a' f -> evC a f = evC a' f
  | .dnf D, h => h D (List.Mem.head [])
  | .cnf C, h => cnf_det a a' C (h (negD C) (List.Mem.head []))
  | .orL l, h => evO_det a a' l (fun g hg D hD => h D (lv_sub l g hg D hD))
  | .andL l, h => evA_det a a' l (fun g hg D hD => h D (lv_sub l g hg D hD))
theorem evO_det (a a' : Nat -> Bool) : forall l : List LC, (forall g, g ∈ l -> DAgr a a' g) ->
    evCO a l = evCO a' l
  | [], _ => rfl
  | f :: l, h => by
    show (evC a f || evCO a l) = (evC a' f || evCO a' l)
    rw [evC_det a a' f (h f (List.Mem.head l)), evO_det a a' l (fun g hg => h g (List.Mem.tail f hg))]
theorem evA_det (a a' : Nat -> Bool) : forall l : List LC, (forall g, g ∈ l -> DAgr a a' g) ->
    evCA a l = evCA a' l
  | [], _ => rfl
  | f :: l, h => by
    show (evC a f && evCA a l) = (evC a' f && evCA a' l)
    rw [evC_det a a' f (h f (List.Mem.head l)), evA_det a a' l (fun g hg => h g (List.Mem.tail f hg))]
end

end Found.Pnp505

#print axioms Found.Pnp505.term_negT
#print axioms Found.Pnp505.dnf_negD'
#print axioms Found.Pnp505.not_inj
#print axioms Found.Pnp505.cnf_det
#print axioms Found.Pnp505.evC_det
#print axioms Found.Pnp505.evO_det
#print axioms Found.Pnp505.evA_det
