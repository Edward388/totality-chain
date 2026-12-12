/-
  T330 piece 465. found/Pnp465 -- the leaves of the step circuit use only variables left free by
  the restriction (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.4;
  needed to rename the variables before the next level is counted).

  Short paths of a good decision tree (Pnp343 Good) are terms with distinct variables, all free
  under the restriction (shortA_ok, Pnp387 FreeD). A variable left free after writing a list of
  answers was free before (updL_none). Every output leaf of the switching algorithm on a region
  (Pnp455 regOut) has this property for the restriction (out_ok), substituting such leaves keeps
  it (allT_subL), negation keeps it (allT_neg), and so every leaf term of the step circuit of
  Pnp461 has distinct variables, all free under rho (step_free).
    * shortA_ok, updL_none, freeD_mono, cst_ok, out_ok, allTL_cons, allT_subL, allTL_subL,
      allT_neg, allTL_neg, regC_free, step_free.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp461
import found.Pnp387
import found.Pnp104
import found.Pnp115
import found.Pnp327
import found.Pnp329
import found.Pnp337
import found.Pnp339
import found.Pnp342
import found.Pnp343
import found.Pnp344
import found.Pnp362
import found.Pnp369
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp444
import found.Pnp451
import found.Pnp455
import found.Pnp456
import found.Pnp457
import found.Pnp459
import found.Pnp460

namespace Found.Pnp465

open Found.Pnp327 (upd upd_other)
open Found.Pnp329 (Cons)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs ct)
open Found.Pnp327 (upd_same)
open Found.Pnp342 (sub_upd)
open Found.Pnp343 (Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp104 (mem_app_or)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT AllTL FreeD freeD_negT good_node leafD_nil allT_or allT_and allT_orL allT_andL col_allT)
open Found.Pnp444 (shortA shortT)
open Found.Pnp451 (InReg)
open Found.Pnp455 (regOut reg_out cstL walk)
open Found.Pnp456 (AllD AllDL subL subLL split_map app_assoc' map_app')
open Found.Pnp457 (regC app_nil')
open Found.Pnp459 (map_unit)
open Found.Pnp460 (negC negCL AllC lay_neg alld_neg)
open Found.Pnp461 (kd pre stepC lay_alld lay_allc)
open Found.Pnp362 (mem_app_l mem_app_r)

/-- Short paths of a good tree are terms with distinct variables free under rho. -/
theorem shortA_ok (c : Bool) : forall (T : DT) (k : Nat) (rho : Nat -> Option Bool), Good rho T ->
    forall t, t ∈ shortA c T k -> FreeD rho t
  | .leaf b, _, _, _, t, ht => by
    rw [leafD_nil b c t ht]
    exact And.intro (fun _ hu => nomatch hu) True.intro
  | .node _ _ _, 0, _, _, _, ht => nomatch ht
  | .node v l r, k + 1, rho, h, t, ht => by
    have ⟨h0, hl, hr⟩ := good_node rho v l r h
    have key : forall (b : Bool) (T : DT),
        (forall t', t' ∈ shortA c T k -> FreeD (upd rho v b) t') ->
        forall t, t ∈ (shortA c T k).map (List.cons (b, v)) -> FreeD rho t := by
      intro b T ih t ht
      have ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (shortA c T k) t ht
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
    | inl h1 => exact key false l (shortA_ok c l k (upd rho v false) hl) t h1
    | inr h2 => exact key true r (shortA_ok c r k (upd rho v true) hr) t h2

/-- A variable free after writing answers was free before. -/
theorem updL_none : forall (q : List (Nat × Bool)) (c : Nat -> Option Bool) (u : Nat),
    updL c q u = none -> c u = none
  | [], _, _, h => h
  | (v, b) :: q, c, u, h => by
    have h1 : upd c v b u = none := updL_none q (upd c v b) u h
    cases e : Nat.beq u v with
    | false => rw [upd_other c v u b e] at h1; exact h1
    | true =>
      have h2 : upd c v b u = some b := by
        unfold upd; rw [e]
      rw [h2] at h1
      cases h1

theorem allT_mono (P Q : Term -> Prop) (hPQ : forall t, P t -> Q t) (f : LC) (h : AllT P f) : AllT Q f :=
  fun D hD t ht => hPQ t (h D hD t ht)

theorem freeD_mono (q : List (Nat × Bool)) (rho : Nat -> Option Bool) (t : Term) (h : FreeD (updL rho q) t) :
    FreeD rho t := ⟨fun u hu => updL_none q rho u (h.1 u hu), h.2⟩

theorem cst_ok (rho : Nat -> Option Bool) : forall c : Bool, AllT (FreeD rho) (cstL c)
  | true => fun D hD t ht => by
    cases hD with
    | head => cases ht
    | tail _ h2 => cases h2
  | false => fun D hD t ht => by
    cases hD with
    | head =>
      cases ht with
      | head => exact And.intro (fun _ hu => nomatch hu) True.intro
      | tail _ h3 => cases h3
    | tail _ h2 => cases h2

/-- Every output leaf on a region has its variables free under the restriction. -/
theorem out_ok (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool))
    (m : List Bool) (o : LC), o ∈ regOut k Ds rho p m -> AllT (FreeD rho) o
  | [], _, _, _, _, h => nomatch h
  | _ :: _, _, _, [], _, h => nomatch h
  | D :: Ds, rho, p, false :: m, o, h => by
    cases h with
    | head =>
      intro D' hD' t ht
      cases hD' with
      | tail _ h2 => cases h2
      | head =>
        have ⟨c, cm, tc⟩ := mem_map_inv negT (negD (shortT false k (ct D rho))) t ht
        have ⟨t0, m0, c0⟩ := mem_map_inv negT (shortT false k (ct D rho)) c cm
        rw [tc, c0]
        exact freeD_negT rho _ (freeD_negT rho t0 (shortA_ok false (ct D rho) k rho (ct_good D rho) t0 m0))
    | tail _ h' => exact out_ok k Ds rho p m o h'
  | D :: Ds, rho, p, true :: m, o, h => by
    cases h with
    | head => exact cst_ok rho _
    | tail _ h' =>
      exact allT_mono _ _ (fun t ht => freeD_mono _ rho t ht) o (out_ok k Ds _ _ m o h')

theorem allTL_cons (P : Term -> Prop) (x : LC) (l : List LC) (h1 : AllT P x) (h2 : AllTL P l) :
    AllTL P (x :: l) := fun g hg => by
  cases hg with
  | head => exact h1
  | tail _ h' => exact h2 g h'

mutual
/-- Putting leaves with property P in place of the DNF leaves gives property P. -/
theorem allT_subL (P : Term -> Prop) : forall (f : LC) (os rest : List LC), AllD f ->
    os.map (fun _ => ()) = (lvD f).map (fun _ => ()) -> (forall o, o ∈ os -> AllT P o) ->
    AllT P (subL f (os ++ rest)).1 /\ (subL f (os ++ rest)).2 = rest
  | .dnf _, [], _, _, h, _ => by cases h
  | .dnf _, o :: os, rest, _, h, hw => by
    injection h with _ h2
    cases os with
    | nil => exact ⟨hw o (List.Mem.head _), rfl⟩
    | cons _ _ => cases h2
  | .cnf _, _, _, hd, _, _ => False.elim hd
  | .orL l, os, rest, hd, h, hw => by
    have r := allTL_subL P l os rest hd h hw
    exact ⟨allT_or P _ r.1, r.2⟩
  | .andL l, os, rest, hd, h, hw => by
    have r := allTL_subL P l os rest hd h hw
    exact ⟨allT_and P _ r.1, r.2⟩
theorem allTL_subL (P : Term -> Prop) : forall (l : List LC) (os rest : List LC), AllDL l ->
    os.map (fun _ => ()) = (Found.Pnp385.lvDL l).map (fun _ => ()) -> (forall o, o ∈ os -> AllT P o) ->
    AllTL P (subLL l (os ++ rest)).1 /\ (subLL l (os ++ rest)).2 = rest
  | [], [], _, _, _, _ => ⟨(fun _ hg => nomatch hg), rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | f :: l, os, rest, hd, h, hw => by
    have h' : os.map (fun _ => ()) =
        (lvD f).map (fun _ => ()) ++ (Found.Pnp385.lvDL l).map (fun _ => ()) := by
      rw [h]; exact map_app' _ (lvD f) (Found.Pnp385.lvDL l)
    obtain ⟨o1, o2, e, h1, h2⟩ := split_map _ _ _ os h'
    have hw1 : forall o, o ∈ o1 -> AllT P o := fun o ho => by
      rw [e] at hw; exact hw o (mem_app_l _ _ ho)
    have hw2 : forall o, o ∈ o2 -> AllT P o := fun o ho => by
      rw [e] at hw; exact hw o (mem_app_r _ _ ho)
    rw [e, app_assoc']
    have r1 := allT_subL P f o1 (o2 ++ rest) hd.1 h1 hw1
    have r2 := allTL_subL P l o2 rest hd.2 h2 hw2
    show AllTL P ((subL f (o1 ++ (o2 ++ rest))).1 :: (subLL l (subL f (o1 ++ (o2 ++ rest))).2).1) /\
      (subLL l (subL f (o1 ++ (o2 ++ rest))).2).2 = rest
    rw [r1.2]
    exact ⟨allTL_cons P _ _ r1.1 r2.1, r2.2⟩
end

mutual
/-- Negation keeps a leaf property closed under negating terms. -/
theorem allT_neg (P : Term -> Prop) (hP : forall t, P t -> P (negT t)) : forall f : LC, AllT P f -> AllT P (negC f)
  | .dnf D, h => fun D' hD' t ht => by
    cases hD' with
    | tail _ h2 => cases h2
    | head =>
      have ⟨c, cm, tc⟩ := mem_map_inv negT (negD D) t ht
      have ⟨t0, m0, c0⟩ := mem_map_inv negT D c cm
      rw [tc, c0]
      exact hP _ (hP t0 (h D (List.Mem.head _) t0 m0))
  | .cnf C, h => fun D' hD' t ht => by
    cases hD' with
    | tail _ h2 => cases h2
    | head => exact h (negD C) (List.Mem.head _) t ht
  | .orL l, h => allT_and P (negCL l) (allTL_neg P hP l (allT_orL P l h))
  | .andL l, h => allT_or P (negCL l) (allTL_neg P hP l (allT_andL P l h))
theorem allTL_neg (P : Term -> Prop) (hP : forall t, P t -> P (negT t)) : forall l : List LC, AllTL P l -> AllTL P (negCL l)
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => allTL_cons P _ _ (allT_neg P hP f (h f (List.Mem.head l)))
      (allTL_neg P hP l (fun x hx => h x (List.Mem.tail f hx)))
end

/-- The region circuit has its leaf variables free under the restriction. -/
theorem regC_free (k : Nat) (f : LC) (hf : AllD f) (a : Nat -> Bool) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho) (hr : InReg k a (lvD f) rho pm) :
    AllT (FreeD rho) (col (regC k f rho pm)) := by
  have hv := reg_out k a (lvD f) rho pm hc hr
  have hu := map_unit _ _ _ _ hv
  have hs := allT_subL (FreeD rho) f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu
    (out_ok k (lvD f) rho pm.1 pm.2)
  rw [app_nil'] at hs
  exact col_allT _ _ hs.1

/-- The step circuit has its leaf variables free under the restriction. -/
theorem step_free (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (a : Nat -> Bool)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho)
    (hr : InReg k a (lvD (pre (t + 1) b f)) rho pm) :
    AllT (FreeD rho) (stepC k t b f rho pm) := by
  unfold pre at hr
  unfold stepC
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hr
    exact regC_free k f (lay_alld (t + 1) b f hl e) a rho pm hc hr
  | false =>
    rw [e] at hr
    exact allT_neg _ (freeD_negT rho) _ (regC_free k (negC f) (alld_neg f (lay_allc (t + 1) b f hl e)) a rho pm hc hr)

end Found.Pnp465

#print axioms Found.Pnp465.shortA_ok
#print axioms Found.Pnp465.updL_none
#print axioms Found.Pnp465.allT_mono
#print axioms Found.Pnp465.freeD_mono
#print axioms Found.Pnp465.cst_ok
#print axioms Found.Pnp465.out_ok
#print axioms Found.Pnp465.allTL_cons
#print axioms Found.Pnp465.allT_subL
#print axioms Found.Pnp465.allTL_subL
#print axioms Found.Pnp465.allT_neg
#print axioms Found.Pnp465.allTL_neg
#print axioms Found.Pnp465.regC_free
#print axioms Found.Pnp465.step_free
