/-
  T330 piece 387. found/Pnp387 -- after a switch the leaf terms use distinct variables left free by
  the restriction (route W: forty-ninth piece, the depth induction for bounded-depth circuits).

  Every term on a path of a canonical tree (Pnp343.ct_good: every path queries free variables, each
  once) has distinct variables, all free in rho (paths_ok). The leaf DNFs of sw rho f (Pnp385.lvD)
  are such path terms, up to negating twice (sw_ok), and collapsing keeps every property of leaf
  terms (col_allT; merged leaves carry the terms of the leaves they merge). So after a switch and a
  collapse every leaf term is consistent (Pnp350.Cst, dist_cst) and lives on the free variables of
  rho: the input the next layer of the switching lemma (Pnp377.good_layer) asks for.
    * FreeD, AllT, AllTL;
    * good_node, leafD_nil, mem_vs, vs_negT, paths_ok, dist_cst, allT_or, allT_and, allT_orL,
      allT_andL, allT_mergeA, allT_mergeO, col_allT, colL_allT, sw_ok, swL_ok, step_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp385
import found.Pnp350

namespace Found.Pnp387

open Found.RootComp (Lit CNF)
open Found.Pnp327 (upd upd_same)
open Found.Pnp329 (beq_eq)
open Found.Pnp337 (Term DNF negT negL negD)
open Found.Pnp339 (DT vs ct)
open Found.Pnp341 (Follows)
open Found.Pnp342 (sub_upd)
open Found.Pnp343 (Good ct_good)
open Found.Pnp350 (Cst)
open Found.Pnp375 (pathsT leafD)
open Found.Pnp123 (Dist)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp104 (mem_app_or)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp381 (cnfOf dnfOf catC catD)
open Found.Pnp383 (LC sw swL allCnf allDnf mergeA mergeO col colL all_cnf_ev all_dnf_ev)
open Found.Pnp384 (mergeA_none mergeO_none mergeA_some mergeO_some)
open Found.Pnp385 (lvD lvDL mem_lvL mem_catC mem_catD mem_map' app_mem_l app_mem_r)

/-- Distinct variables, all free in rho. -/
def FreeD (rho : Nat -> Option Bool) (t : Term) : Prop :=
  (forall u, u ∈ vs t -> rho u = none) /\ Dist (vs t)

/-- Every leaf term of f has the property P. -/
def AllT (P : Term -> Prop) (f : LC) : Prop := forall D, D ∈ lvD f -> forall t, t ∈ D -> P t

def AllTL (P : Term -> Prop) (l : List LC) : Prop := forall g, g ∈ l -> AllT P g

theorem good_node (rho : Nat -> Option Bool) (v : Nat) (l r : DT) (h : Good rho (.node v l r)) :
    rho v = none /\ Good (upd rho v false) l /\ Good (upd rho v true) r :=
  And.intro (h [(v, false)] l (And.intro rfl rfl)).1
    (And.intro (fun p T' hf => (h ((v, false) :: p) T' (And.intro rfl hf)).2)
      (fun p T' hf => (h ((v, true) :: p) T' (And.intro rfl hf)).2))

theorem leafD_nil : forall (b c : Bool) (t : Term), t ∈ leafD b c -> t = []
  | true, true, _, h => by
    cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | true, false, _, h => nomatch h
  | false, true, _, h => nomatch h
  | false, false, _, h => by
    cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2

theorem mem_vs : forall (t : Term) (l : Lit), l ∈ t -> l.2 ∈ vs t
  | [], _, h => nomatch h
  | m :: t, l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_vs t l h2)

theorem vs_negT : forall t : Term, vs (negT t) = vs t
  | [] => rfl
  | l :: t => congrArg (List.cons l.2) (vs_negT t)

/-- Path terms of a good tree: distinct variables, all free. -/
theorem paths_ok (c : Bool) : forall (T : DT) (rho : Nat -> Option Bool), Good rho T ->
    forall t, t ∈ pathsT c T -> FreeD rho t
  | .leaf b, rho, _, t, ht => by
    rw [leafD_nil b c t ht]
    exact And.intro (fun _ hu => nomatch hu) True.intro
  | .node v l r, rho, h, t, ht => by
    have ⟨h0, hl, hr⟩ := good_node rho v l r h
    have key : forall (b : Bool) (T : DT), Good (upd rho v b) T ->
        (forall t', t' ∈ pathsT c T -> FreeD (upd rho v b) t') ->
        forall t, t ∈ (pathsT c T).map (List.cons (b, v)) -> FreeD rho t := by
      intro b T _ ih t ht
      have ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (pathsT c T) t ht
      rw [e]
      have ⟨f1, d1⟩ := ih t' m
      refine And.intro ?_ (And.intro ?_ d1)
      · intro u hu
        cases mem_cons_cases hu with
        | inl eu => rw [eu]; exact h0
        | inr hu' => exact sub_upd rho v b u (f1 u hu')
      · intro u hu evu
        have hf := f1 u hu
        rw [evu.symm, upd_same rho v b] at hf
        cases hf
    cases mem_app_or t _ _ ht with
    | inl h1 => exact key false l hl (paths_ok c l (upd rho v false) hl) t h1
    | inr h2 => exact key true r hr (paths_ok c r (upd rho v true) hr) t h2

/-- Distinct variables make a term consistent. -/
theorem dist_cst : forall t : Term, Dist (vs t) -> Cst t
  | [], _ => fun _ _ h => nomatch h
  | m :: t, hd => by
    intro l l' hl hl' e
    cases hl with
    | head =>
      cases hl' with
      | head => rfl
      | tail _ h2 => exact False.elim (hd.1 l'.2 (mem_vs t l' h2) e)
    | tail _ h1 =>
      cases hl' with
      | head => exact False.elim (hd.1 l.2 (mem_vs t l h1) e.symm)
      | tail _ h2 => exact dist_cst t hd.2 l l' h1 h2 e

theorem lv_sub : forall (l : List LC) (g : LC), g ∈ l -> forall D, D ∈ lvD g -> D ∈ lvDL l
  | [], _, hg, _, _ => nomatch hg
  | f :: l, g, hg, D, hD => by
    cases hg with
    | head => exact app_mem_l D (lvD f) (lvDL l) hD
    | tail _ h2 => exact app_mem_r D (lvD f) (lvDL l) (lv_sub l g h2 D hD)

theorem allT_or (P : Term -> Prop) (l : List LC) (h : AllTL P l) : AllT P (.orL l) := fun D hD t ht => by
  have ⟨g, m, hg⟩ := mem_lvL l D hD
  exact h g m D hg t ht

theorem allT_and (P : Term -> Prop) (l : List LC) (h : AllTL P l) : AllT P (.andL l) := fun D hD t ht => by
  have ⟨g, m, hg⟩ := mem_lvL l D hD
  exact h g m D hg t ht

theorem allT_orL (P : Term -> Prop) (l : List LC) (h : AllT P (.orL l)) : AllTL P l :=
  fun g hg D hD t ht => h D (lv_sub l g hg D hD) t ht

theorem allT_andL (P : Term -> Prop) (l : List LC) (h : AllT P (.andL l)) : AllTL P l :=
  fun g hg D hD t ht => h D (lv_sub l g hg D hD) t ht

theorem allT_mergeA (P : Term -> Prop) (l : List LC) (h : AllTL P l) : AllT P (mergeA l) := by
  cases e : allCnf l with
  | none =>
    rw [mergeA_none l e]
    exact allT_and P l h
  | some Cs =>
    rw [mergeA_some l Cs e]
    intro D hD t ht
    have hD' : D = negD (catC Cs) := by
      cases hD with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [hD'] at ht
    have ⟨c, cm, tc⟩ := mem_map_inv negT (catC Cs) t ht
    have ⟨C, Cm, cC⟩ := mem_catC c Cs cm
    have hl : LC.cnf C ∈ l := by
      rw [(all_cnf_ev l Cs e).symm]
      exact mem_map' LC.cnf C Cs Cm
    have hn := h (LC.cnf C) hl (negD C) (List.Mem.head []) (negT c) (mem_map' negT c C cC)
    rw [tc]
    exact hn

theorem allT_mergeO (P : Term -> Prop) (l : List LC) (h : AllTL P l) : AllT P (mergeO l) := by
  cases e : allDnf l with
  | none =>
    rw [mergeO_none l e]
    exact allT_or P l h
  | some Ds =>
    rw [mergeO_some l Ds e]
    intro D hD t ht
    have hD' : D = catD Ds := by
      cases hD with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [hD'] at ht
    have ⟨D1, Dm, tD⟩ := mem_catD t Ds ht
    have hl : LC.dnf D1 ∈ l := by
      rw [(all_dnf_ev l Ds e).symm]
      exact mem_map' LC.dnf D1 Ds Dm
    exact h (LC.dnf D1) hl D1 (List.Mem.head []) t tD

mutual
/-- Collapsing keeps every property of leaf terms. -/
theorem col_allT (P : Term -> Prop) : forall f : LC, AllT P f -> AllT P (col f)
  | .dnf _, h => h
  | .cnf _, h => h
  | .orL l, h => allT_mergeO P (colL l) (colL_allT P l (allT_orL P l h))
  | .andL l, h => allT_mergeA P (colL l) (colL_allT P l (allT_andL P l h))
theorem colL_allT (P : Term -> Prop) : forall l : List LC, AllTL P l -> AllTL P (colL l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => fun g hg => by
    cases hg with
    | head => exact col_allT P f (h f (List.Mem.head l))
    | tail _ h2 => exact colL_allT P l (fun x hx => h x (List.Mem.tail f hx)) g h2
end

theorem freeD_negT (rho : Nat -> Option Bool) (t : Term) (h : FreeD rho t) : FreeD rho (negT t) := by
  unfold FreeD
  rw [vs_negT]
  exact h

mutual
/-- After a switch every leaf term has distinct variables, all free in rho. -/
theorem sw_ok (rho : Nat -> Option Bool) : forall f : LC, AllT (FreeD rho) (sw rho f)
  | .dnf D => fun D' hD' t ht => by
    have e : D' = negD (cnfOf rho D) := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht
    have ⟨c, cm, tc⟩ := mem_map_inv negT (cnfOf rho D) t ht
    have ⟨t0, m0, c0⟩ := mem_map_inv negT (pathsT false (ct D rho)) c cm
    rw [tc, c0]
    exact freeD_negT rho _ (freeD_negT rho t0 (paths_ok false (ct D rho) rho (ct_good D rho) t0 m0))
  | .cnf C => fun D' hD' t ht => by
    have e : D' = dnfOf rho C := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht
    exact paths_ok false (ct (negD C) rho) rho (ct_good (negD C) rho) t ht
  | .orL l => allT_or (FreeD rho) (swL rho l) (swL_ok rho l)
  | .andL l => allT_and (FreeD rho) (swL rho l) (swL_ok rho l)
theorem swL_ok (rho : Nat -> Option Bool) : forall l : List LC, AllTL (FreeD rho) (swL rho l)
  | [] => fun _ hg => nomatch hg
  | f :: l => fun g hg => by
    cases hg with
    | head => exact sw_ok rho f
    | tail _ h2 => exact swL_ok rho l g h2
end

/-- After a switch and a collapse every leaf term is consistent and lives on free variables. -/
theorem step_ok (rho : Nat -> Option Bool) (f : LC) :
    AllT (fun t => (forall u, u ∈ vs t -> rho u = none) /\ Cst t) (col (sw rho f)) :=
  fun D hD t ht =>
    have h := col_allT (FreeD rho) (sw rho f) (sw_ok rho f) D hD t ht
    And.intro h.1 (dist_cst t h.2)

end Found.Pnp387

#print axioms Found.Pnp387.good_node
#print axioms Found.Pnp387.leafD_nil
#print axioms Found.Pnp387.mem_vs
#print axioms Found.Pnp387.vs_negT
#print axioms Found.Pnp387.paths_ok
#print axioms Found.Pnp387.dist_cst
#print axioms Found.Pnp387.lv_sub
#print axioms Found.Pnp387.allT_or
#print axioms Found.Pnp387.allT_and
#print axioms Found.Pnp387.allT_orL
#print axioms Found.Pnp387.allT_andL
#print axioms Found.Pnp387.allT_mergeA
#print axioms Found.Pnp387.allT_mergeO
#print axioms Found.Pnp387.col_allT
#print axioms Found.Pnp387.colL_allT
#print axioms Found.Pnp387.freeD_negT
#print axioms Found.Pnp387.sw_ok
#print axioms Found.Pnp387.swL_ok
#print axioms Found.Pnp387.step_ok
