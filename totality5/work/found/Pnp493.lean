/-
  T330 piece 493. found/Pnp493 -- leaf terms of a circuit with a conjoined CNF (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; bookkeeping of the variables
  of the next-level circuits).

  A property P of leaf terms that holds for the leaf terms of f and for the negated clauses of C
  holds for the leaf terms of addC C f (allT_addC); one that holds for the leaf terms of f and for
  the one-literal terms of the clauses of C holds for the leaf terms of addD C s f (allT_addD).
    * leaf_cnf, allT_addC, allTL_addCO, allTL_addCA, allT_addD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp490
import found.Pnp337
import found.Pnp362
import found.Pnp369
import found.Pnp383
import found.Pnp385
import found.Pnp387
import found.Pnp487

namespace Found.Pnp493

open Found.RootComp (CNF Clause Lit)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp387 (AllT AllTL allT_or allT_and allT_orL allT_andL)
open Found.Pnp487 (addC addCO addCA)
open Found.Pnp490 (clD cDs addD)

theorem leaf_cnf (P : Term -> Prop) (C1 C2 : CNF) (h1 : forall t, t ∈ negD C1 -> P t)
    (h2 : forall c, c ∈ C2 -> P (negT c)) : forall t, t ∈ negD (C1 ++ C2) -> P t := by
  intro t ht
  obtain ⟨c, hc, e⟩ := mem_map_inv negT _ t ht
  rw [e]
  cases mem_app_inv _ _ hc with
  | inl h => exact h1 (negT c) (Found.Pnp368.mem_map' negT C1 c h)
  | inr h => exact h2 c h

mutual
theorem allT_addC (P : Term -> Prop) (C : CNF) (hC : forall c, c ∈ C -> P (negT c)) :
    forall f : LC, AllT P f -> AllT P (addC C f)
  | .dnf D, h => h
  | .cnf C', h => fun D hD t ht => by
    cases Found.Pnp115.mem_cons_cases hD with
    | inl e =>
      rw [e] at ht
      exact leaf_cnf P C' C (h (negD C') (List.Mem.head [])) hC t ht
    | inr h' => exact nomatch h'
  | .orL l, h => allT_or P _ (allTL_addCO P C hC l (allT_orL P l h))
  | .andL l, h => allT_and P _ (allTL_addCA P C hC l (allT_andL P l h))
theorem allTL_addCO (P : Term -> Prop) (C : CNF) (hC : forall c, c ∈ C -> P (negT c)) :
    forall l : List LC, AllTL P l -> AllTL P (addCO C l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => fun g hg => by
    cases Found.Pnp115.mem_cons_cases hg with
    | inl e => rw [e]; exact allT_addC P C hC f (h f (List.Mem.head l))
    | inr h' => exact allTL_addCO P C hC l (fun g' hg' => h g' (List.Mem.tail f hg')) g h'
theorem allTL_addCA (P : Term -> Prop) (C : CNF) (hC : forall c, c ∈ C -> P (negT c)) :
    forall l : List LC, AllTL P l -> AllTL P (addCA C l)
  | [], _ => fun g hg => by
    cases Found.Pnp115.mem_cons_cases hg with
    | inl e =>
      rw [e]
      intro D hD t ht
      cases Found.Pnp115.mem_cons_cases hD with
      | inl e2 =>
        rw [e2] at ht
        obtain ⟨c, hc, e3⟩ := mem_map_inv negT _ t ht
        rw [e3]
        exact hC c hc
      | inr h' => exact nomatch h'
    | inr h' => exact nomatch h'
  | f :: l, h => fun g hg => by
    cases Found.Pnp115.mem_cons_cases hg with
    | inl e => rw [e]; exact allT_addC P C hC f (h f (List.Mem.head l))
    | inr h' => exact h g (List.Mem.tail f h')
end

theorem allT_cDs (P : Term -> Prop) (C : CNF) (hC : forall c, c ∈ C -> forall l : Lit, l ∈ c -> P [l]) :
    AllTL P (cDs C) := by
  intro g hg D hD t ht
  obtain ⟨c, hc, e⟩ := mem_map_inv _ _ g hg
  rw [e] at hD
  cases Found.Pnp115.mem_cons_cases hD with
  | inl e2 =>
    rw [e2] at ht
    obtain ⟨l, hl, e3⟩ := mem_map_inv _ _ t ht
    rw [e3]
    exact hC c hc l hl
  | inr h' => exact nomatch h'

theorem allT_addD (P : Term -> Prop) (C : CNF) (hC : forall c, c ∈ C -> forall l : Lit, l ∈ c -> P [l]) :
    forall (s : Nat) (f : LC), AllT P f -> AllT P (addD C s f)
  | 0, _, h => h
  | s + 1, .dnf _, h => h
  | s + 1, .cnf _, h => h
  | s + 1, .orL l, h => by
    have hl := allT_orL P l h
    refine allT_or P _ (fun g hg => ?_)
    obtain ⟨y, hy, e⟩ := mem_map_inv _ _ g hg
    rw [e]
    exact allT_addD P C hC s y (hl y hy)
  | 0 + 1, .andL l, h => by
    have hl := allT_andL P l h
    refine allT_and P _ (fun g hg => ?_)
    have hg' : g ∈ l ++ cDs C := hg
    cases mem_app_inv _ _ hg' with
    | inl h1 => exact hl g h1
    | inr h2 => exact allT_cDs P C hC g h2
  | s + 1 + 1, .andL [], h => h
  | s + 1 + 1, .andL (f :: l), h => by
    have hl := allT_andL P (f :: l) h
    refine allT_and P _ (fun g hg => ?_)
    cases Found.Pnp115.mem_cons_cases hg with
    | inl e => rw [e]; exact allT_addD P C hC (s + 1) f (hl f (List.Mem.head l))
    | inr h' => exact hl g (List.Mem.tail f h')

end Found.Pnp493

#print axioms Found.Pnp493.leaf_cnf
#print axioms Found.Pnp493.allT_addC
#print axioms Found.Pnp493.allTL_addCO
#print axioms Found.Pnp493.allTL_addCA
#print axioms Found.Pnp493.allT_cDs
#print axioms Found.Pnp493.allT_addD
