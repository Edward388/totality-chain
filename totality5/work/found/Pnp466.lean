/-
  T330 piece 466. found/Pnp466 -- one level of the depth reduction followed by renaming the free
  variables (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.4, in the
  form needed for counting the next level).

  If the leaf variables of f are in S, so are those of the step circuit (step_inS; through the
  short paths of canonical trees, shortA_in, and the region outputs, out_inS). Width at most k of
  every clause and term (Pnp459 Wd) gives width at most k of every leaf term (wd_allT). For a
  restriction vector v of length n, GR k t b f v pm renames the free variables of v in the step
  circuit to 0, 1, ... (Pnp393 posL, freesK). If the leaf variables of the layered circuit f are
  below n and the assignment extV v c lies in the region pm, then GR is layered with t levels, its
  leaf terms are consistent, have variables below the number of stars of v and width at most k,
  and its value at c is the value of f at extV v c (layerR).
    * GR;
    * shortA_in, out_inS, regC_inS, step_inS, wd_allT, wdL_allT, layerR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp465
import found.Pnp412
import found.Pnp104
import found.Pnp115
import found.Pnp329
import found.Pnp337
import found.Pnp339
import found.Pnp350
import found.Pnp365
import found.Pnp366
import found.Pnp369
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp389
import found.Pnp391
import found.Pnp393
import found.Pnp444
import found.Pnp451
import found.Pnp455
import found.Pnp456
import found.Pnp457
import found.Pnp459
import found.Pnp460
import found.Pnp461

namespace Found.Pnp466

open Found.Pnp329 (Cons)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs ct)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp104 (mem_app_or)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC evC col ev_col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp387 (AllT AllTL FreeD leafD_nil allT_or allT_and allT_orL allT_andL col_allT dist_cst)
open Found.Pnp389 (renC ren_allT vs_ren len_ren)
open Found.Pnp391 (PathV pnode InS inS_negT ct_in)
open Found.Pnp393 (freesK posL extV freesK_len freesK_mem posL_lt posL_inj cons_ext eval_ren)
open Found.Pnp412 (lay_ren dist_map)
open Found.Pnp444 (shortA shortT)
open Found.Pnp451 (InReg)
open Found.Pnp455 (regOut reg_out cstL)
open Found.Pnp456 (AllD)
open Found.Pnp457 (regC app_nil')
open Found.Pnp459 (Wd WdL map_unit)
open Found.Pnp460 (negC lay_neg alld_neg len_negD_mem)
open Found.Pnp461 (kd pre stepC lay_alld lay_allc step_any)
open Found.Pnp465 (allTL_cons allT_subL allT_neg step_free)

/-- Short paths of a tree with paths in S have their variables in S. -/
theorem shortA_in (S : Nat -> Prop) (c : Bool) : forall (T : DT) (k : Nat), PathV S T ->
    forall t, t ∈ shortA c T k -> InS S t
  | .leaf b, _, _, t, ht, u, hu => by
    rw [leafD_nil b c t ht] at hu
    cases hu
  | .node _ _ _, 0, _, _, ht, _, _ => nomatch ht
  | .node v l r, k + 1, h, t, ht, u, hu => by
    have ⟨hv, hl, hr⟩ := pnode S v l r h
    have key : forall (b : Bool) (T : DT), (forall t', t' ∈ shortA c T k -> InS S t') ->
        forall t, t ∈ (shortA c T k).map (List.cons (b, v)) -> forall u, u ∈ vs t -> S u := by
      intro b T ih t ht u hu
      have ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (shortA c T k) t ht
      rw [e] at hu
      cases mem_cons_cases hu with
      | inl eu => rw [eu]; exact hv
      | inr hu' => exact ih t' m u hu'
    cases mem_app_or t _ _ ht with
    | inl h1 => exact key false l (shortA_in S c l k hl) t h1 u hu
    | inr h2 => exact key true r (shortA_in S c r k hr) t h2 u hu

/-- The region outputs have their variables in S when the DNFs have. -/
theorem out_inS (S : Nat -> Prop) (k : Nat) : forall (Ds : List DNF), (forall D, D ∈ Ds -> forall t, t ∈ D -> InS S t) ->
    forall (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool) (o : LC),
    o ∈ regOut k Ds rho p m -> AllT (InS S) o
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, _, _, _, [], _, h => nomatch h
  | D :: Ds, hD, rho, p, false :: m, o, h => by
    have hD' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> InS S t := fun D' h' => hD D' (List.Mem.tail D h')
    cases h with
    | head =>
      intro D' hD2 t ht
      cases hD2 with
      | tail _ h2 => cases h2
      | head =>
        have ⟨c, cm, tc⟩ := mem_map_inv negT (negD (shortT false k (ct D rho))) t ht
        have ⟨t0, m0, c0⟩ := mem_map_inv negT (shortT false k (ct D rho)) c cm
        rw [tc, c0]
        exact inS_negT S _ (inS_negT S t0
          (shortA_in S false (ct D rho) k (ct_in S D (hD D (List.Mem.head Ds)) rho) t0 m0))
    | tail _ h' => exact out_inS S k Ds hD' rho p m o h'
  | D :: Ds, hD, rho, p, true :: m, o, h => by
    have hD' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> InS S t := fun D' h' => hD D' (List.Mem.tail D h')
    cases h with
    | head =>
      intro D' hD2 t ht u hu
      have e : forall c : Bool, D' ∈ lvD (cstL c) -> t ∈ D' -> False := fun c => by
        cases c with
        | true =>
          intro h1 h2
          cases h1 with
          | head => cases h2
          | tail _ h3 => cases h3
        | false =>
          intro h1 h2
          cases h1 with
          | head =>
            cases h2 with
            | head => cases hu
            | tail _ h3 => cases h3
          | tail _ h3 => cases h3
      exact False.elim (e _ hD2 ht)
    | tail _ h' => exact out_inS S k Ds hD' _ _ m o h'

theorem regC_inS (S : Nat -> Prop) (k : Nat) (f : LC) (hf : AllD f) (hS : AllT (InS S) f) (a : Nat -> Bool)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho)
    (hr : InReg k a (lvD f) rho pm) : AllT (InS S) (col (regC k f rho pm)) := by
  have hv := reg_out k a (lvD f) rho pm hc hr
  have hu := map_unit _ _ _ _ hv
  have hs := allT_subL (InS S) f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu
    (out_inS S k (lvD f) hS rho pm.1 pm.2)
  rw [app_nil'] at hs
  exact col_allT _ _ hs.1

/-- The step circuit keeps the leaf variables in S. -/
theorem step_inS (S : Nat -> Prop) (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f)
    (hS : AllT (InS S) f) (a : Nat -> Bool)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho)
    (hr : InReg k a (lvD (pre (t + 1) b f)) rho pm) :
    AllT (InS S) (stepC k t b f rho pm) := by
  unfold pre at hr
  unfold stepC
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hr
    exact regC_inS S k f (lay_alld (t + 1) b f hl e) hS a rho pm hc hr
  | false =>
    rw [e] at hr
    exact allT_neg _ (inS_negT S) _ (regC_inS S k (negC f) (alld_neg f (lay_allc (t + 1) b f hl e))
      (allT_neg _ (inS_negT S) f hS) a rho pm hc hr)

mutual
/-- Width at most k of clauses and terms bounds every leaf term. -/
theorem wd_allT (k : Nat) : forall f : LC, Wd k f -> AllT (fun u => u.length <= k) f
  | .dnf D, h => fun D' hD' t ht => by
    cases hD' with
    | head => exact h t ht
    | tail _ h2 => cases h2
  | .cnf C, h => fun D' hD' t ht => by
    cases hD' with
    | head => exact len_negD_mem k C h t ht
    | tail _ h2 => cases h2
  | .orL l, h => allT_or _ l (wdL_allT k l h)
  | .andL l, h => allT_and _ l (wdL_allT k l h)
theorem wdL_allT (k : Nat) : forall l : List LC, WdL k l -> AllTL (fun u => u.length <= k) l
  | [], _ => fun _ hg => nomatch hg
  | f :: l, h => allTL_cons _ f l (wd_allT k f h.1) (wdL_allT k l h.2)
end

/-- Step on the region pm of the restriction of v, then rename the free variables of v. -/
def GR (k t : Nat) (b : Bool) (f : LC) (v : List (Option Bool)) (pm : List (Nat × Bool) × List Bool) : LC :=
  renC (posL (freesK 0 v)) (stepC k t b f (get v) pm)

/-- One level with renaming. -/
theorem layerR (k t n : Nat) (b : Bool) (f : LC) (v : List (Option Bool)) (hv : v.length = n)
    (hl : Lay (t + 1) b f) (hS : AllT (InS (fun x => x < n)) f) (c : Nat -> Bool)
    (pm : List (Nat × Bool) × List Bool) (hr : InReg k (extV v c) (lvD (pre (t + 1) b f)) (get v) pm) :
    Lay t b (GR k t b f v pm) /\
      AllT (fun u => Cst u /\ InS (fun x => x < stars v) u /\ u.length <= k) (GR k t b f v pm) /\
      evC c (GR k t b f v pm) = evC (extV v c) f := by
  have hc := cons_ext v c
  obtain ⟨h1, h2, h3⟩ := step_any k t b f hl (extV v c) (get v) pm hc hr
  have hfree := step_free k t b f hl (extV v c) (get v) pm hc hr
  have hin := step_inS (fun x => x < n) k t b f hl hS (extV v c) (get v) pm hc hr
  have hwd := wd_allT k _ h2
  have memF : forall D, D ∈ lvD (stepC k t b f (get v) pm) -> forall u, u ∈ D -> forall x, x ∈ vs u ->
      x ∈ freesK 0 v := by
    intro D hD u hu x hx
    have h4 := freesK_mem 0 v x ((hfree D hD u hu).1 x hx) (by rw [hv]; exact hin D hD u hu x hx)
    rw [Nat.zero_add] at h4
    exact h4
  refine ⟨lay_ren _ t b _ h1, ?_, ?_⟩
  · refine ren_allT _ (posL (freesK 0 v)) _ (fun D hD u hu => ⟨?_, ?_, ?_⟩)
    · apply dist_cst
      rw [vs_ren]
      exact dist_map _ (vs u) (hfree D hD u hu).2
        (fun x x' hx hx' e => posL_inj (freesK 0 v) x x' (memF D hD u hu x hx) (memF D hD u hu x' hx') e)
    · intro y hy
      show y < stars v
      rw [vs_ren] at hy
      have ⟨x, hx, ey⟩ := mem_map_inv _ (vs u) y hy
      rw [ey, ← freesK_len 0 v]
      exact posL_lt (freesK 0 v) x (memF D hD u hu x hx)
    · rw [len_ren]
      exact hwd D hD u hu
  · show evC c (renC (posL (freesK 0 v)) (stepC k t b f (get v) pm)) = evC (extV v c) f
    rw [eval_ren v c _ (fun D hD u hu => (hfree D hD u hu).1), h3]

end Found.Pnp466

#print axioms Found.Pnp466.shortA_in
#print axioms Found.Pnp466.out_inS
#print axioms Found.Pnp466.regC_inS
#print axioms Found.Pnp466.step_inS
#print axioms Found.Pnp466.wd_allT
#print axioms Found.Pnp466.wdL_allT
#print axioms Found.Pnp466.layerR
