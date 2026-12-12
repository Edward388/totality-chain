/-
  T330 piece 467. found/Pnp467 -- the shape of the step circuit on every listed region, without an
  assignment in the region (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Lemma 3.4; needed so that the invariant of the nested count (Pnp464) holds for every choice).

  A listed region has one mask bit per DNF (regs_mask), so the switching algorithm outputs one leaf
  per DNF (out_shape). Hence on every listed region pm of the DNFs of pre f the step circuit is
  layered with one level less, has width at most k, and all its leaf terms have distinct variables
  free under the restriction and in S when those of f are (stepA). After renaming the free
  variables of a restriction vector v, the circuit GR has t levels and consistent leaf terms of
  width at most k on variables below the number of stars of v (layerA).
    * regs_mask, out_shape, regionA, stepA, layerA.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp466
import found.Pnp337
import found.Pnp339
import found.Pnp350
import found.Pnp362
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
import found.Pnp412
import found.Pnp446
import found.Pnp455
import found.Pnp456
import found.Pnp457
import found.Pnp458
import found.Pnp459
import found.Pnp460
import found.Pnp461
import found.Pnp465

namespace Found.Pnp467

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT FreeD freeD_negT col_allT dist_cst)
open Found.Pnp389 (renC ren_allT vs_ren len_ren)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp393 (freesK posL freesK_len freesK_mem posL_lt posL_inj)
open Found.Pnp412 (lay_ren dist_map)
open Found.Pnp446 (regs mem_bindL)
open Found.Pnp455 (regOut)
open Found.Pnp456 (AllD)
open Found.Pnp457 (regC app_nil')
open Found.Pnp458 (lay_rep rep_subL)
open Found.Pnp459 (Wd wd_subL wd_col out_cnf out_wd)
open Found.Pnp460 (negC lay_neg alld_neg wd_neg)
open Found.Pnp461 (kd pre stepC lay_alld lay_allc)
open Found.Pnp465 (allT_subL allT_neg out_ok)
open Found.Pnp466 (GR out_inS wd_allT)
open Found.Pnp337 (not_not')

/-- A listed region has one mask bit per DNF. -/
theorem regs_mask (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool),
    pm ∈ regs k Ds rho -> pm.2.length = Ds.length
  | [], _, pm, h => by
    cases h with
    | head => rfl
    | tail _ h' => cases h'
  | D :: Ds, rho, pm, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ pm h1
      rw [e]
      exact congrArg Nat.succ (regs_mask k Ds rho x hx)
    | inr h2 =>
      obtain ⟨q, _, hq⟩ := mem_bindL _ pm _ h2
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ pm hq
      rw [e]
      exact congrArg Nat.succ (regs_mask k Ds _ x hx)

/-- One output leaf per DNF. -/
theorem out_shape (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool))
    (m : List Bool), m.length = Ds.length ->
    (regOut k Ds rho p m).map (fun _ => ()) = Ds.map (fun _ => ())
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, [], h => by cases h
  | D :: Ds, rho, p, false :: m, h =>
    congrArg (List.cons ()) (out_shape k Ds rho p m (Nat.succ.inj h))
  | D :: Ds, rho, p, true :: m, h =>
    congrArg (List.cons ()) (out_shape k Ds _ _ m (Nat.succ.inj h))

/-- The collapsed region circuit on every listed region. -/
theorem regionA (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (hf : AllD f) (S : Nat -> Prop)
    (hS : AllT (InS S) f) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool)
    (hm : pm ∈ regs k (lvD f) rho) :
    Lay t b (col (regC k f rho pm)) /\ Wd k (col (regC k f rho pm)) /\
      AllT (FreeD rho) (col (regC k f rho pm)) /\ AllT (InS S) (col (regC k f rho pm)) := by
  have hu := out_shape k (lvD f) rho pm.1 pm.2 (regs_mask k (lvD f) rho pm hm)
  have hrep := rep_subL f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_cnf k (lvD f) rho pm.1 pm.2)
  have hwd := wd_subL k f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_wd k (lvD f) rho pm.1 pm.2)
  have hfr := allT_subL (FreeD rho) f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_ok k (lvD f) rho pm.1 pm.2)
  have hin := allT_subL (InS S) f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_inS S k (lvD f) hS rho pm.1 pm.2)
  rw [app_nil'] at hrep hwd hfr hin
  exact ⟨lay_rep t b f _ hl hrep.1, wd_col k _ hwd.1, col_allT _ _ hfr.1, col_allT _ _ hin.1⟩

/-- The step circuit on every listed region. -/
theorem stepA (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (S : Nat -> Prop) (hS : AllT (InS S) f)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hm : pm ∈ regs k (lvD (pre (t + 1) b f)) rho) :
    Lay t b (stepC k t b f rho pm) /\ Wd k (stepC k t b f rho pm) /\
      AllT (FreeD rho) (stepC k t b f rho pm) /\ AllT (InS S) (stepC k t b f rho pm) := by
  unfold pre at hm
  unfold stepC
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hm
    exact regionA k t b f hl (lay_alld (t + 1) b f hl e) S hS rho pm hm
  | false =>
    rw [e] at hm
    have hn := lay_neg (t + 1) b f hl
    obtain ⟨h1, h2, h3, h4⟩ := regionA k t (!b) (negC f) hn (alld_neg f (lay_allc (t + 1) b f hl e)) S
      (allT_neg _ (inS_negT S) f hS) rho pm hm
    refine ⟨?_, wd_neg k _ h2, allT_neg _ (freeD_negT rho) _ h3, allT_neg _ (inS_negT S) _ h4⟩
    have h5 := lay_neg t (!b) _ h1
    rw [not_not'] at h5
    exact h5

/-- One level with renaming, on every listed region. -/
theorem layerA (k t n : Nat) (b : Bool) (f : LC) (v : List (Option Bool)) (hv : v.length = n)
    (hl : Lay (t + 1) b f) (hS : AllT (InS (fun x => x < n)) f)
    (pm : List (Nat × Bool) × List Bool) (hm : pm ∈ regs k (lvD (pre (t + 1) b f)) (get v)) :
    Lay t b (GR k t b f v pm) /\
      AllT (fun u => Cst u /\ InS (fun x => x < stars v) u /\ u.length <= k) (GR k t b f v pm) := by
  obtain ⟨h1, h2, hfree, hin⟩ := stepA k t b f hl (fun x => x < n) hS (get v) pm hm
  have hwd := wd_allT k _ h2
  have memF : forall D, D ∈ lvD (stepC k t b f (get v) pm) -> forall u, u ∈ D -> forall x, x ∈ vs u ->
      x ∈ freesK 0 v := by
    intro D hD u hu x hx
    have h4 := freesK_mem 0 v x ((hfree D hD u hu).1 x hx) (by rw [hv]; exact hin D hD u hu x hx)
    rw [Nat.zero_add] at h4
    exact h4
  refine ⟨lay_ren _ t b _ h1, ?_⟩
  refine ren_allT _ (posL (freesK 0 v)) _ (fun D hD u hu => ⟨?_, ?_, ?_⟩)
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

end Found.Pnp467

#print axioms Found.Pnp467.regs_mask
#print axioms Found.Pnp467.out_shape
#print axioms Found.Pnp467.regionA
#print axioms Found.Pnp467.stepA
#print axioms Found.Pnp467.layerA
