/-
  T330 piece 389. found/Pnp389 -- renaming the variables of a layered circuit (route W: fiftieth
  piece, the depth induction for bounded-depth circuits).

  To apply the switching lemma again after a restriction, the circuit is moved to the free
  variables of the restriction, renamed 0..d-1. renC sigma f replaces every variable v by sigma v.
    * ev_ren: evC a (renC sigma f) = evC (a o sigma) f;
    * evC_congr: two assignments that agree on every variable of every leaf term give the same
      value (the leaf terms of a CNF leaf are the negated clauses, with the same variables);
    * ren_allT: a property of leaf terms of renC sigma f follows from the property of the renamed
      leaf terms of f.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp387

namespace Found.Pnp389

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp337 (Term DNF evalTerm evalDNF negT negL negD)
open Found.Pnp339 (vs)
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp385 (lvD lvDL mem_map')
open Found.Pnp387 (AllT AllTL vs_negT allT_orL allT_andL allT_or allT_and mem_vs)
open Found.Pnp369 (mem_map_inv)

def renLit (sigma : Nat -> Nat) (l : Lit) : Lit := (l.1, sigma l.2)
def renT (sigma : Nat -> Nat) (t : Term) : Term := t.map (renLit sigma)
def renD (sigma : Nat -> Nat) (D : DNF) : DNF := D.map (renT sigma)

mutual
def renC (sigma : Nat -> Nat) : LC -> LC
  | .dnf D => .dnf (renD sigma D)
  | .cnf C => .cnf (renD sigma C)
  | .orL l => .orL (renCL sigma l)
  | .andL l => .andL (renCL sigma l)
def renCL (sigma : Nat -> Nat) : List LC -> List LC
  | [] => []
  | f :: l => renC sigma f :: renCL sigma l
end

theorem lit_ren (a : Nat -> Bool) (sigma : Nat -> Nat) (l : Lit) :
    evalLit a (renLit sigma l) = evalLit (fun v => a (sigma v)) l := rfl

theorem term_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall t : Term,
    evalTerm a (renT sigma t) = evalTerm (fun v => a (sigma v)) t
  | [] => rfl
  | l :: t => congrArg (fun x => evalLit (fun v => a (sigma v)) l && x) (term_ren a sigma t)

theorem clause_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall c : Clause,
    evalClause a (renT sigma c) = evalClause (fun v => a (sigma v)) c
  | [] => rfl
  | l :: c => congrArg (fun x => evalLit (fun v => a (sigma v)) l || x) (clause_ren a sigma c)

theorem dnf_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall D : DNF,
    evalDNF a (renD sigma D) = evalDNF (fun v => a (sigma v)) D
  | [] => rfl
  | t :: D => by
    show (evalTerm a (renT sigma t) || evalDNF a (renD sigma D)) = _
    rw [term_ren, dnf_ren a sigma D]
    rfl

theorem cnf_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall C : CNF,
    evalCNF a (renD sigma C) = evalCNF (fun v => a (sigma v)) C
  | [] => rfl
  | c :: C => by
    show (evalClause a (renT sigma c) && evalCNF a (renD sigma C)) = _
    rw [clause_ren, cnf_ren a sigma C]
    rfl

mutual
theorem ev_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall f : LC,
    evC a (renC sigma f) = evC (fun v => a (sigma v)) f
  | .dnf D => dnf_ren a sigma D
  | .cnf C => cnf_ren a sigma C
  | .orL l => evO_ren a sigma l
  | .andL l => evA_ren a sigma l
theorem evO_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall l : List LC,
    evCO a (renCL sigma l) = evCO (fun v => a (sigma v)) l
  | [] => rfl
  | f :: l => by
    show (evC a (renC sigma f) || evCO a (renCL sigma l)) = _
    rw [ev_ren a sigma f, evO_ren a sigma l]
    rfl
theorem evA_ren (a : Nat -> Bool) (sigma : Nat -> Nat) : forall l : List LC,
    evCA a (renCL sigma l) = evCA (fun v => a (sigma v)) l
  | [] => rfl
  | f :: l => by
    show (evC a (renC sigma f) && evCA a (renCL sigma l)) = _
    rw [ev_ren a sigma f, evA_ren a sigma l]
    rfl
end

/-! ## Values depend only on the variables of the leaf terms -/

/-- a and a' agree on the variables of t. -/
def Agr (a a' : Nat -> Bool) (t : Term) : Prop := forall u, u ∈ vs t -> a u = a' u

theorem lit_congr (a a' : Nat -> Bool) (l : Lit) (h : a l.2 = a' l.2) : evalLit a l = evalLit a' l := by
  unfold evalLit
  rw [h]

theorem term_congr (a a' : Nat -> Bool) : forall t : Term, Agr a a' t -> evalTerm a t = evalTerm a' t
  | [], _ => rfl
  | l :: t, h => by
    show (evalLit a l && evalTerm a t) = (evalLit a' l && evalTerm a' t)
    rw [lit_congr a a' l (h l.2 (List.Mem.head _)), term_congr a a' t (fun u hu => h u (List.Mem.tail _ hu))]

theorem clause_congr (a a' : Nat -> Bool) : forall c : Clause, Agr a a' c -> evalClause a c = evalClause a' c
  | [], _ => rfl
  | l :: c, h => by
    show (evalLit a l || evalClause a c) = (evalLit a' l || evalClause a' c)
    rw [lit_congr a a' l (h l.2 (List.Mem.head _)), clause_congr a a' c (fun u hu => h u (List.Mem.tail _ hu))]

theorem dnf_congr (a a' : Nat -> Bool) : forall D : DNF, (forall t, t ∈ D -> Agr a a' t) ->
    evalDNF a D = evalDNF a' D
  | [], _ => rfl
  | t :: D, h => by
    show (evalTerm a t || evalDNF a D) = (evalTerm a' t || evalDNF a' D)
    rw [term_congr a a' t (h t (List.Mem.head _)), dnf_congr a a' D (fun s hs => h s (List.Mem.tail _ hs))]

theorem cnf_congr (a a' : Nat -> Bool) : forall C : CNF, (forall t, t ∈ negD C -> Agr a a' t) ->
    evalCNF a C = evalCNF a' C
  | [], _ => rfl
  | c :: C, h => by
    have hc : Agr a a' c := by
      intro u hu
      have h1 := h (negT c) (List.Mem.head _) u
      rw [vs_negT] at h1
      exact h1 hu
    show (evalClause a c && evalCNF a C) = (evalClause a' c && evalCNF a' C)
    rw [clause_congr a a' c hc, cnf_congr a a' C (fun s hs => h s (List.Mem.tail _ hs))]

mutual
theorem evC_congr (a a' : Nat -> Bool) : forall f : LC, AllT (Agr a a') f -> evC a f = evC a' f
  | .dnf D, h => dnf_congr a a' D (h D (List.Mem.head []))
  | .cnf C, h => cnf_congr a a' C (h (negD C) (List.Mem.head []))
  | .orL l, h => evO_congr a a' l (allT_orL (Agr a a') l h)
  | .andL l, h => evA_congr a a' l (allT_andL (Agr a a') l h)
theorem evO_congr (a a' : Nat -> Bool) : forall l : List LC, AllTL (Agr a a') l -> evCO a l = evCO a' l
  | [], _ => rfl
  | f :: l, h => by
    show (evC a f || evCO a l) = (evC a' f || evCO a' l)
    rw [evC_congr a a' f (h f (List.Mem.head l)), evO_congr a a' l (fun g hg => h g (List.Mem.tail f hg))]
theorem evA_congr (a a' : Nat -> Bool) : forall l : List LC, AllTL (Agr a a') l -> evCA a l = evCA a' l
  | [], _ => rfl
  | f :: l, h => by
    show (evC a f && evCA a l) = (evC a' f && evCA a' l)
    rw [evC_congr a a' f (h f (List.Mem.head l)), evA_congr a a' l (fun g hg => h g (List.Mem.tail f hg))]
end

/-! ## Leaf terms of a renamed circuit -/

theorem negT_ren (sigma : Nat -> Nat) : forall c : Clause, negT (renT sigma c) = renT sigma (negT c)
  | [] => rfl
  | l :: c => congrArg (List.cons (negL (renLit sigma l))) (negT_ren sigma c)

theorem mem_ren (sigma : Nat -> Nat) (t : Term) (D : DNF) (h : t ∈ renD sigma D) :
    Exists fun t0 => t0 ∈ D /\ t = renT sigma t0 :=
  mem_map_inv (renT sigma) D t h

mutual
theorem ren_allT (P : Term -> Prop) (sigma : Nat -> Nat) : forall f : LC,
    AllT (fun t => P (renT sigma t)) f -> AllT P (renC sigma f)
  | .dnf D, h => fun D' hD' t ht => by
    have e : D' = renD sigma D := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht
    have ⟨t0, m0, et⟩ := mem_ren sigma t D ht
    rw [et]
    exact h D (List.Mem.head []) t0 m0
  | .cnf C, h => fun D' hD' t ht => by
    have e : D' = negD (renD sigma C) := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht
    have ⟨c, cm, ec⟩ := mem_map_inv negT (renD sigma C) t ht
    have ⟨c0, m0, e0⟩ := mem_ren sigma c C cm
    rw [ec, e0, negT_ren]
    exact h (negD C) (List.Mem.head []) (negT c0) (mem_map' negT c0 C m0)
  | .orL l, h => allT_or P (renCL sigma l) (renL_allT P sigma l (allT_orL _ l h))
  | .andL l, h => allT_and P (renCL sigma l) (renL_allT P sigma l (allT_andL _ l h))
theorem renL_allT (P : Term -> Prop) (sigma : Nat -> Nat) : forall l : List LC,
    AllTL (fun t => P (renT sigma t)) l -> AllTL P (renCL sigma l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => fun g hg => by
    cases hg with
    | head => exact ren_allT P sigma f (h f (List.Mem.head l))
    | tail _ h2 => exact renL_allT P sigma l (fun x hx => h x (List.Mem.tail f hx)) g h2
end

theorem vs_ren (sigma : Nat -> Nat) : forall t : Term, vs (renT sigma t) = (vs t).map sigma
  | [] => rfl
  | l :: t => congrArg (List.cons (sigma l.2)) (vs_ren sigma t)

theorem len_ren (sigma : Nat -> Nat) : forall t : Term, (renT sigma t).length = t.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (len_ren sigma t)

end Found.Pnp389

#print axioms Found.Pnp389.lit_ren
#print axioms Found.Pnp389.term_ren
#print axioms Found.Pnp389.clause_ren
#print axioms Found.Pnp389.dnf_ren
#print axioms Found.Pnp389.cnf_ren
#print axioms Found.Pnp389.ev_ren
#print axioms Found.Pnp389.evO_ren
#print axioms Found.Pnp389.evA_ren
#print axioms Found.Pnp389.lit_congr
#print axioms Found.Pnp389.term_congr
#print axioms Found.Pnp389.clause_congr
#print axioms Found.Pnp389.dnf_congr
#print axioms Found.Pnp389.cnf_congr
#print axioms Found.Pnp389.evC_congr
#print axioms Found.Pnp389.evO_congr
#print axioms Found.Pnp389.evA_congr
#print axioms Found.Pnp389.negT_ren
#print axioms Found.Pnp389.mem_ren
#print axioms Found.Pnp389.ren_allT
#print axioms Found.Pnp389.renL_allT
#print axioms Found.Pnp389.vs_ren
#print axioms Found.Pnp389.len_ren
