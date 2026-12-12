/-
  T330 piece 499. found/Pnp499 -- the leaf terms of the next-level circuit are consistent (route
  W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; no leaf term of the next
  level contains a variable and its negation, so the switching counts apply again).

  Paths cut at length k of a good tree are terms with distinct variables, free under the
  restriction (longA_ok). So every clause of the region CNF has distinct variables (rc_dist), and
  after renaming to the stars of v it still has (rcr_dist). Hence every leaf term of the next-level
  circuit NX x is consistent (nx_cst).
    * longA_ok, litC_dist, rcF_dist, rc_dist, rcr_dist, cst_one, nx_cst.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp498
import found.Pnp123
import found.Pnp327
import found.Pnp337
import found.Pnp339
import found.Pnp342
import found.Pnp343
import found.Pnp344
import found.Pnp350
import found.Pnp362
import found.Pnp365
import found.Pnp369
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp389
import found.Pnp391
import found.Pnp393
import found.Pnp412
import found.Pnp444
import found.Pnp446
import found.Pnp461
import found.Pnp465
import found.Pnp467
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp483
import found.Pnp485
import found.Pnp486
import found.Pnp488
import found.Pnp489
import found.Pnp491
import found.Pnp492
import found.Pnp493

namespace Found.Pnp499

open Found.RootComp (CNF Clause Lit)
open Found.Pnp123 (Dist)
open Found.Pnp327 (upd upd_same)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs ct)
open Found.Pnp342 (sub_upd)
open Found.Pnp343 (Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp365 (get)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT FreeD freeD_negT good_node dist_cst)
open Found.Pnp389 (renT vs_ren)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL freesK_mem posL_inj)
open Found.Pnp412 (dist_map)
open Found.Pnp444 (longA longT)
open Found.Pnp446 (regs)
open Found.Pnp461 (kd pre)
open Found.Pnp465 (allT_mono)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice cst_negT)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp483 (fill_len)
open Found.Pnp485 (pre_inS)
open Found.Pnp486 (cut)
open Found.Pnp488 (litC rcF rcAll)
open Found.Pnp489 (rc_free)
open Found.Pnp491 (RCr selC NX)
open Found.Pnp492 (rc_in)
open Found.Pnp493 (allT_addC allT_addD)

/-- Paths cut at length k of a good tree are terms with distinct variables free under rho. -/
theorem longA_ok : forall (T : DT) (k : Nat) (rho : Nat -> Option Bool), Good rho T ->
    forall t, t ∈ longA T k -> FreeD rho t
  | .leaf _, _, _, _, _, ht => nomatch ht
  | .node _ _ _, 0, _, _, t, ht => by
    cases Found.Pnp115.mem_cons_cases ht with
    | inl e => rw [e]; exact And.intro (fun _ hu => nomatch hu) True.intro
    | inr h' => exact nomatch h'
  | .node v l r, k + 1, rho, h, t, ht => by
    have ⟨h0, hl, hr⟩ := good_node rho v l r h
    have key : forall (b : Bool) (T : DT),
        (forall t', t' ∈ longA T k -> FreeD (upd rho v b) t') ->
        forall t, t ∈ (longA T k).map (List.cons (b, v)) -> FreeD rho t := by
      intro b T ih t ht
      have ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (longA T k) t ht
      rw [e]
      have ⟨f1, d1⟩ := ih t' m
      refine And.intro ?_ (And.intro ?_ d1)
      · intro u hu
        cases Found.Pnp115.mem_cons_cases hu with
        | inl eu => rw [eu]; exact h0
        | inr hu' => exact sub_upd rho v b u (f1 u hu')
      · intro u hu evu
        have hf := f1 u hu
        rw [evu.symm, upd_same rho v b] at hf
        cases hf
    cases mem_app_inv _ _ ht with
    | inl h1 => exact key false l (longA_ok l k (upd rho v false) hl) t h1
    | inr h2 => exact key true r (longA_ok r k (upd rho v true) hr) t h2

theorem litC_dist : forall (p : List (Nat × Bool)) (c : Clause), c ∈ litC p -> Dist (vs c)
  | [], _, h => nomatch h
  | (_, _) :: p, c, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact ⟨fun _ h2 => (nomatch h2), True.intro⟩
    | inr h' => exact litC_dist p c h'

theorem rcF_dist (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool)
    (c : Clause), c ∈ rcF k Ds rho p m -> Dist (vs c)
  | [], _, _, [], _, h => nomatch h
  | [], _, _, _ :: _, c, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact True.intro
    | inr h' => exact nomatch h'
  | _ :: _, _, _, [], c, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact True.intro
    | inr h' => exact nomatch h'
  | D :: Ds, rho, p, false :: m, c, h => by
    have h' : c ∈ negD (longT k (ct D rho)) ++ rcF k Ds rho p m := h
    cases mem_app_inv _ _ h' with
    | inl h1 =>
      obtain ⟨t, ht, e⟩ := mem_map_inv negT _ c h1
      rw [e]
      exact (freeD_negT rho t (longA_ok (ct D rho) k rho (ct_good D rho) t ht)).2
    | inr h2 => exact rcF_dist k Ds rho p m c h2
  | D :: Ds, rho, p, true :: m, c, h =>
    rcF_dist k Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m c h

theorem rc_dist (k : Nat) (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool))
    (m : List Bool) (c : Clause) (h : c ∈ rcAll k Ds rho p m) : Dist (vs c) := by
  have h' : c ∈ litC p ++ rcF k Ds rho p m := h
  cases mem_app_inv _ _ h' with
  | inl h1 => exact litC_dist p c h1
  | inr h2 => exact rcF_dist k Ds rho p m c h2

/-- The renamed region CNF has clauses with distinct variables. -/
theorem rcr_dist (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hS : AllT (InS (fun x => x < l + d)) f)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    forall c, c ∈ RCr k (lvD (pre (t + 2) b f)) x -> Dist (vs c) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hfree := rc_free k _ (get x.1.1) (x.1.2, x.2) hreg'
  have hin := rc_in (fun w => w < l + d) k _ (pre_inS _ (t + 2) b f hS) (get x.1.1) (x.1.2, x.2) hreg'
  intro c hc
  obtain ⟨c0, hc0, e⟩ := mem_map_inv (renT (posL (freesK 0 x.1.1))) _ c hc
  have memF : forall w, w ∈ vs c0 -> w ∈ freesK 0 x.1.1 := by
    intro w hw
    have hm := freesK_mem 0 x.1.1 w (hfree c0 hc0 w hw) (by rw [hvl]; exact hin c0 hc0 w hw)
    rw [Nat.zero_add] at hm
    exact hm
  rw [e, vs_ren]
  exact dist_map _ (vs c0) (rc_dist k _ _ _ _ c0 hc0)
    (fun w w' hw hw' ew => posL_inj (freesK 0 x.1.1) w w' (memF w hw) (memF w' hw') ew)

theorem cst_one (l : Lit) : Cst [l] := fun a a' ha ha' _ => by
  cases Found.Pnp115.mem_cons_cases ha with
  | inl e =>
    cases Found.Pnp115.mem_cons_cases ha' with
    | inl e' => rw [e, e']
    | inr h' => exact nomatch h'
  | inr h' => exact nomatch h'

/-- Every leaf term of the next-level circuit is consistent. -/
theorem nx_cst (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    AllT Cst (NX k t b f x) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hG := allT_mono _ Cst (fun s hs => hs.1) _
    (layerA k (t + 1) (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg').2
  have hr := rcr_dist k t b f l d hS u hu x hx
  show AllT Cst
    (selC (kd (t + 1) b) (RCr k (lvD (pre (t + 2) b f)) x) t
      (Found.Pnp466.GR k (t + 1) b f x.1.1 (x.1.2, x.2)))
  cases kd (t + 1) b with
  | false => exact allT_addC _ _ (fun c hc => cst_negT c (dist_cst c (hr c hc))) _ hG
  | true => exact allT_addD _ _ (fun _ _ lt _ => cst_one lt) (t + 1) _ hG

end Found.Pnp499

#print axioms Found.Pnp499.longA_ok
#print axioms Found.Pnp499.litC_dist
#print axioms Found.Pnp499.rcF_dist
#print axioms Found.Pnp499.rc_dist
#print axioms Found.Pnp499.rcr_dist
#print axioms Found.Pnp499.cst_one
#print axioms Found.Pnp499.nx_cst
