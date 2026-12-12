/-
  T330 piece 391. found/Pnp391 -- canonical trees query only variables of their DNF, so switching
  keeps every leaf variable inside any set S that holds the variables of the leaves (route W:
  fifty-first piece, the depth induction for bounded-depth circuits).
    * PathV S T: every variable on every path of T is in S;
    * qry_in, ct_in: the canonical tree of D asks only variables of terms of D;
    * pnode, paths_in: path terms of a tree with PathV S have their variables in S;
    * sw_in, step_in: if every leaf term of f has its variables in S, so has every leaf term of
      col (sw rho f) (with S = (fun u => u < n) the switched circuit stays on n variables).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp389

namespace Found.Pnp391

open Found.Pnp327 (upd)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT qry vs ct)
open Found.Pnp341 (Follows)
open Found.Pnp375 (pathsT)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp104 (mem_app_or)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp381 (cnfOf dnfOf)
open Found.Pnp383 (LC sw swL col)
open Found.Pnp385 (lvD mem_map')
open Found.Pnp387 (AllT AllTL leafD_nil vs_negT allT_or allT_and allT_orL allT_andL col_allT)

/-- Every variable on every path of T is in S. -/
def PathV (S : Nat -> Prop) (T : DT) : Prop :=
  forall (p : List (Nat × Bool)) (T' : DT), Follows p T T' -> forall x, x ∈ p -> S x.1

theorem pathV_leaf (S : Nat -> Prop) (b : Bool) : PathV S (.leaf b)
  | [], _, _, _, hx => by cases hx
  | _ :: _, _, hf, _, _ => False.elim hf

theorem qry_in (S : Nat -> Prop) (k : (Nat -> Option Bool) -> DT) (hk : forall r, PathV S (k r)) :
    forall (l : List Nat) (rho : Nat -> Option Bool), (forall v, v ∈ l -> S v) -> PathV S (qry k l rho)
  | [], rho, _ => hk rho
  | v :: l, rho, hl => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e]
    have hl' : forall u, u ∈ l -> S u := fun u hu => hl u (List.Mem.tail v hu)
    cases rho v with
    | some _ => exact qry_in S k hk l rho hl'
    | none =>
      intro p T' hf x hx
      cases p with
      | nil => cases hx
      | cons y p =>
        obtain ⟨w, b⟩ := y
        obtain ⟨ew, hf'⟩ := hf
        cases mem_cons_cases hx with
        | inl ex => rw [ex]; show S w; rw [ew]; exact hl v (List.Mem.head l)
        | inr hx' =>
          cases b with
          | true => exact qry_in S k hk l (upd rho v true) hl' p T' hf' x hx'
          | false => exact qry_in S k hk l (upd rho v false) hl' p T' hf' x hx'

/-- The canonical tree of D asks only variables of the terms of D. -/
theorem ct_in (S : Nat -> Prop) : forall (D : DNF), (forall t, t ∈ D -> forall u, u ∈ vs t -> S u) ->
    forall rho : Nat -> Option Bool, PathV S (ct D rho)
  | [], _, rho => pathV_leaf S false
  | t :: D, hD, rho => by
    have e : ct (t :: D) rho = (match Found.Pnp339.falsT rho t with
        | true => ct D rho
        | false => qry (fun r => match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
            | true => .leaf true
            | false => ct D r) (vs t) rho) := rfl
    rw [e]
    have hD' : forall s, s ∈ D -> forall u, u ∈ vs s -> S u := fun s hs => hD s (List.Mem.tail t hs)
    cases Found.Pnp339.falsT rho t with
    | true => exact ct_in S D hD' rho
    | false =>
      refine qry_in S _ (fun r => ?_) (vs t) rho (hD t (List.Mem.head D))
      show PathV S (match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
        | true => .leaf true
        | false => ct D r)
      cases Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
      | true => exact pathV_leaf S true
      | false => exact ct_in S D hD' r

theorem pnode (S : Nat -> Prop) (v : Nat) (l r : DT) (h : PathV S (.node v l r)) :
    S v /\ PathV S l /\ PathV S r :=
  And.intro (h [(v, false)] l (And.intro rfl rfl) (v, false) (List.Mem.head _))
    (And.intro (fun p T' hf x hx => h ((v, false) :: p) T' (And.intro rfl hf) x (List.Mem.tail _ hx))
      (fun p T' hf x hx => h ((v, true) :: p) T' (And.intro rfl hf) x (List.Mem.tail _ hx)))

/-- Path terms of T have their variables in S. -/
theorem paths_in (S : Nat -> Prop) (c : Bool) : forall T : DT, PathV S T ->
    forall t, t ∈ pathsT c T -> forall u, u ∈ vs t -> S u
  | .leaf b, _, t, ht, u, hu => by
    rw [leafD_nil b c t ht] at hu
    cases hu
  | .node v l r, h, t, ht, u, hu => by
    have ⟨hv, hl, hr⟩ := pnode S v l r h
    have key : forall (b : Bool) (T : DT),
        (forall t', t' ∈ pathsT c T -> forall u, u ∈ vs t' -> S u) ->
        forall t, t ∈ (pathsT c T).map (List.cons (b, v)) -> forall u, u ∈ vs t -> S u := by
      intro b T ih t ht u hu
      have ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (pathsT c T) t ht
      rw [e] at hu
      cases mem_cons_cases hu with
      | inl eu => rw [eu]; exact hv
      | inr hu' => exact ih t' m u hu'
    cases mem_app_or t _ _ ht with
    | inl h1 => exact key false l (paths_in S c l hl) t h1 u hu
    | inr h2 => exact key true r (paths_in S c r hr) t h2 u hu

/-- Variables of a term are in S. -/
def InS (S : Nat -> Prop) (t : Term) : Prop := forall u, u ∈ vs t -> S u

theorem inS_negT (S : Nat -> Prop) (t : Term) (h : InS S t) : InS S (negT t) := by
  unfold InS
  rw [vs_negT]
  exact h

theorem inS_negT' (S : Nat -> Prop) (t : Term) (h : InS S (negT t)) : InS S t := by
  unfold InS at h
  rw [vs_negT] at h
  exact h

mutual
/-- Switching keeps the leaf variables in S. -/
theorem sw_in (S : Nat -> Prop) (rho : Nat -> Option Bool) : forall f : LC,
    AllT (InS S) f -> AllT (InS S) (sw rho f)
  | .dnf D, h => fun D' hD' t ht => by
    have e : D' = negD (cnfOf rho D) := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht
    have ⟨c, cm, tc⟩ := mem_map_inv negT (cnfOf rho D) t ht
    have ⟨t0, m0, c0⟩ := mem_map_inv negT (pathsT false (ct D rho)) c cm
    rw [tc, c0]
    exact inS_negT S _ (inS_negT S t0
      (paths_in S false (ct D rho) (ct_in S D (h D (List.Mem.head [])) rho) t0 m0))
  | .cnf C, h => fun D' hD' t ht => by
    have e : D' = dnfOf rho C := by
      cases hD' with
      | head => rfl
      | tail _ h2 => exact nomatch h2
    rw [e] at ht
    exact paths_in S false (ct (negD C) rho) (ct_in S (negD C) (h (negD C) (List.Mem.head [])) rho) t ht
  | .orL l, h => allT_or (InS S) (swL rho l) (swL_in S rho l (allT_orL (InS S) l h))
  | .andL l, h => allT_and (InS S) (swL rho l) (swL_in S rho l (allT_andL (InS S) l h))
theorem swL_in (S : Nat -> Prop) (rho : Nat -> Option Bool) : forall l : List LC,
    AllTL (InS S) l -> AllTL (InS S) (swL rho l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => fun g hg => by
    cases hg with
    | head => exact sw_in S rho f (h f (List.Mem.head l))
    | tail _ h2 => exact swL_in S rho l (fun x hx => h x (List.Mem.tail f hx)) g h2
end

theorem step_in (S : Nat -> Prop) (rho : Nat -> Option Bool) (f : LC) (h : AllT (InS S) f) :
    AllT (InS S) (col (sw rho f)) :=
  col_allT (InS S) (sw rho f) (sw_in S rho f h)

end Found.Pnp391

#print axioms Found.Pnp391.pathV_leaf
#print axioms Found.Pnp391.qry_in
#print axioms Found.Pnp391.ct_in
#print axioms Found.Pnp391.pnode
#print axioms Found.Pnp391.paths_in
#print axioms Found.Pnp391.inS_negT
#print axioms Found.Pnp391.inS_negT'
#print axioms Found.Pnp391.sw_in
#print axioms Found.Pnp391.swL_in
#print axioms Found.Pnp391.step_in
