/-
  T330 piece 385. found/Pnp385 -- the bottom fan-in after a good restriction (route W:
  forty-eighth piece, the depth induction for bounded-depth circuits).

  lvD f lists, for every leaf of the layered circuit f (Pnp383.LC), the DNF whose canonical tree
  the switching lemma looks at: a DNF leaf D itself, a CNF leaf C its negation negD C. Narrow s f
  says that every term of these DNFs has fewer than s literals (bottom fan-in below s). If rho is
  good for f (every canonical tree of lvD f has height below s), then sw rho f is narrow
  (sw_narrow, from Pnp378.cnf_width and dnf_width), and collapsing keeps narrowness (col_narrow:
  merged leaves have the clauses, resp. terms, of the leaves they merge). So after a good
  restriction the circuit col (sw rho f) has one level less (Pnp384) and bottom fan-in below s.
    * lvD, lvDL, Narrow, NarrowL;
    * mem_lvL, narrow_or, narrow_and, mem_catC, mem_catD, mem_map', narrow_mergeA, narrow_mergeO,
      app_mem_l, app_mem_r, sw_narrow, swL_narrow, narrowL_cons, narrow_orL, narrow_andL, col_narrow,
      colL_narrow, step_narrow.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp384

namespace Found.Pnp385

open Found.RootComp (Clause CNF)
open Found.Pnp337 (Term DNF negT negD len_negT)
open Found.Pnp339 (ct)
open Found.Pnp340 (ht)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp378 (cnf_width dnf_width)
open Found.Pnp104 (mem_app_or)
open Found.Pnp381 (cnfOf dnfOf catC catD)
open Found.Pnp383 (LC sw swL allCnf allDnf mergeA mergeO col colL all_cnf_ev all_dnf_ev)
open Found.Pnp384 (mergeA_none mergeO_none mergeA_some mergeO_some)

mutual
/-- The DNFs seen by the switching lemma at the leaves. -/
def lvD : LC -> List DNF
  | .dnf D => [D]
  | .cnf C => [negD C]
  | .orL l => lvDL l
  | .andL l => lvDL l
def lvDL : List LC -> List DNF
  | [] => []
  | f :: l => lvD f ++ lvDL l
end

/-- Bottom fan-in below s. -/
def Narrow (s : Nat) (f : LC) : Prop := forall D, D ∈ lvD f -> forall t, t ∈ D -> t.length < s

def NarrowL (s : Nat) (l : List LC) : Prop := forall g, g ∈ l -> Narrow s g

theorem mem_lvL : forall (l : List LC) (D : DNF), D ∈ lvDL l -> Exists fun g => g ∈ l /\ D ∈ lvD g
  | [], _, h => nomatch h
  | g :: l, D, h => by
    cases mem_app_or D (lvD g) (lvDL l) h with
    | inl h1 => exact Exists.intro g (And.intro (List.Mem.head l) h1)
    | inr h2 =>
      have ⟨g', m, h3⟩ := mem_lvL l D h2
      exact Exists.intro g' (And.intro (List.Mem.tail g m) h3)

theorem narrow_or (s : Nat) (l : List LC) (h : NarrowL s l) : Narrow s (.orL l) := fun D hD t ht => by
  have ⟨g, m, hg⟩ := mem_lvL l D hD
  exact h g m D hg t ht

theorem narrow_and (s : Nat) (l : List LC) (h : NarrowL s l) : Narrow s (.andL l) := fun D hD t ht => by
  have ⟨g, m, hg⟩ := mem_lvL l D hD
  exact h g m D hg t ht

theorem mem_catC (c : Clause) : forall Cs : List CNF, c ∈ catC Cs -> Exists fun C => C ∈ Cs /\ c ∈ C
  | [], h => nomatch h
  | C :: Cs, h => by
    cases mem_app_or c C (catC Cs) h with
    | inl h1 => exact Exists.intro C (And.intro (List.Mem.head Cs) h1)
    | inr h2 =>
      have ⟨C', m, h3⟩ := mem_catC c Cs h2
      exact Exists.intro C' (And.intro (List.Mem.tail C m) h3)

theorem mem_catD (t : Term) : forall Ds : List DNF, t ∈ catD Ds -> Exists fun D => D ∈ Ds /\ t ∈ D
  | [], h => nomatch h
  | D :: Ds, h => by
    cases mem_app_or t D (catD Ds) h with
    | inl h1 => exact Exists.intro D (And.intro (List.Mem.head Ds) h1)
    | inr h2 =>
      have ⟨D', m, h3⟩ := mem_catD t Ds h2
      exact Exists.intro D' (And.intro (List.Mem.tail D m) h3)

theorem mem_map' {α β : Type} (f : α -> β) (x : α) : forall l : List α, x ∈ l -> f x ∈ l.map f
  | [], h => nomatch h
  | y :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_map' f x l h2)

/-- A narrow list of leaves merged into one CNF leaf is narrow. -/
theorem narrow_mergeA (s : Nat) (l : List LC) (h : NarrowL s l) : Narrow s (mergeA l) := by
  cases e : allCnf l with
  | none =>
    rw [mergeA_none l e]
    exact narrow_and s l h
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

/-- A narrow list of leaves merged into one DNF leaf is narrow. -/
theorem narrow_mergeO (s : Nat) (l : List LC) (h : NarrowL s l) : Narrow s (mergeO l) := by
  cases e : allDnf l with
  | none =>
    rw [mergeO_none l e]
    exact narrow_or s l h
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

theorem app_mem_l {α : Type} (x : α) : forall (A B : List α), x ∈ A -> x ∈ A ++ B
  | [], _, h => nomatch h
  | y :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (app_mem_l x A B h2)

theorem app_mem_r {α : Type} (x : α) : forall (A B : List α), x ∈ B -> x ∈ A ++ B
  | [], _, h => h
  | _ :: A, B, h => List.Mem.tail _ (app_mem_r x A B h)

mutual
/-- After a good restriction the switched circuit is narrow. -/
theorem sw_narrow (rho : Nat -> Option Bool) (s : Nat) : forall f : LC,
    (forall D, D ∈ lvD f -> ht (ct D rho) < s) -> Narrow s (sw rho f)
  | .dnf D, h => fun D' hD' t ht' => by
    have e : D' = negD (cnfOf rho D) := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht'
    have ⟨c, cm, tc⟩ := mem_map_inv negT (cnfOf rho D) t ht'
    rw [tc, len_negT]
    exact cnf_width D rho s (h D (List.Mem.head [])) c cm
  | .cnf C, h => fun D' hD' t ht' => by
    have e : D' = dnfOf rho C := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht'
    exact dnf_width C rho s (h (negD C) (List.Mem.head [])) t ht'
  | .orL l, h => narrow_or s (swL rho l) (swL_narrow rho s l h)
  | .andL l, h => narrow_and s (swL rho l) (swL_narrow rho s l h)
theorem swL_narrow (rho : Nat -> Option Bool) (s : Nat) : forall l : List LC,
    (forall D, D ∈ lvDL l -> ht (ct D rho) < s) -> NarrowL s (swL rho l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => fun g hg => by
    cases hg with
    | head => exact sw_narrow rho s f (fun D hD => h D (app_mem_l D (lvD f) (lvDL l) hD))
    | tail _ h2 => exact swL_narrow rho s l (fun D hD => h D (app_mem_r D (lvD f) (lvDL l) hD)) g h2
end

theorem narrowL_cons (s : Nat) (f : LC) (l : List LC) (h : NarrowL s (f :: l)) : Narrow s f /\ NarrowL s l :=
  And.intro (h f (List.Mem.head l)) (fun g hg => h g (List.Mem.tail f hg))

theorem narrow_orL (s : Nat) (l : List LC) (h : Narrow s (.orL l)) : NarrowL s l := fun g hg D hD t ht =>
  h D (lv_sub l g hg D hD) t ht
where lv_sub : forall (l : List LC) (g : LC), g ∈ l -> forall D, D ∈ lvD g -> D ∈ lvDL l
  | [], _, hg, _, _ => nomatch hg
  | f :: l, g, hg, D, hD => by
    cases hg with
    | head => exact app_mem_l D (lvD f) (lvDL l) hD
    | tail _ h2 => exact app_mem_r D (lvD f) (lvDL l) (lv_sub l g h2 D hD)

theorem narrow_andL (s : Nat) (l : List LC) (h : Narrow s (.andL l)) : NarrowL s l := fun g hg D hD t ht =>
  h D (narrow_orL.lv_sub l g hg D hD) t ht

mutual
/-- Collapsing keeps narrowness. -/
theorem col_narrow (s : Nat) : forall f : LC, Narrow s f -> Narrow s (col f)
  | .dnf _, h => h
  | .cnf _, h => h
  | .orL l, h => narrow_mergeO s (colL l) (colL_narrow s l (narrow_orL s l h))
  | .andL l, h => narrow_mergeA s (colL l) (colL_narrow s l (narrow_andL s l h))
theorem colL_narrow (s : Nat) : forall l : List LC, NarrowL s l -> NarrowL s (colL l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => fun g hg => by
    cases hg with
    | head => exact col_narrow s f (h f (List.Mem.head l))
    | tail _ h2 => exact colL_narrow s l (fun x hx => h x (List.Mem.tail f hx)) g h2
end

/-- After a restriction good for all leaves, switch-and-collapse gives bottom fan-in below s. -/
theorem step_narrow (rho : Nat -> Option Bool) (s : Nat) (f : LC)
    (h : forall D, D ∈ lvD f -> ht (ct D rho) < s) : Narrow s (col (sw rho f)) :=
  col_narrow s (sw rho f) (sw_narrow rho s f h)

end Found.Pnp385

#print axioms Found.Pnp385.mem_lvL
#print axioms Found.Pnp385.narrow_or
#print axioms Found.Pnp385.narrow_and
#print axioms Found.Pnp385.mem_catC
#print axioms Found.Pnp385.mem_catD
#print axioms Found.Pnp385.mem_map'
#print axioms Found.Pnp385.narrow_mergeA
#print axioms Found.Pnp385.narrow_mergeO
#print axioms Found.Pnp385.app_mem_l
#print axioms Found.Pnp385.app_mem_r
#print axioms Found.Pnp385.sw_narrow
#print axioms Found.Pnp385.swL_narrow
#print axioms Found.Pnp385.narrowL_cons
#print axioms Found.Pnp385.narrow_orL
#print axioms Found.Pnp385.narrow_andL
#print axioms Found.Pnp385.col_narrow
#print axioms Found.Pnp385.colL_narrow
#print axioms Found.Pnp385.step_narrow
