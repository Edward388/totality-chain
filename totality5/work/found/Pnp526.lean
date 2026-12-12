/-
  T330 piece 526. found/Pnp526 -- the work of the last level (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3; each region of the last level is counted by the
  branching search, whose number of leaves is below 2^(stars) by Pnp334.lv_boundK).

  costN m R L is the number of leaves of the branching searches that Pnp522.cntN runs (one for a CNF
  leaf, two for a DNF leaf). With clauses of R and the bottom formula of width at most k + 1 on the
  variables below m, costN <= 2 Bk k m (costN_le). At the last level every region CNF has width at
  most k (rcr_wd0, from Pnp498.rc_wd) and every region has l stars (Pnp503.choice_stars), so
      cost0 = sum over the choices of costN <= |choices| * 2 Bk k l                  (cost0_le).
    * costN, nrm_ok, lv_nrm, wd_app, costN_le, rcr_wd0, cost0, cost0_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp525
import found.Pnp498

namespace Found.Pnp526

open Found.RootComp (Clause CNF)
open Found.Pnp327 (lv)
open Found.Pnp328 (Dist VB free_none)
open Found.Pnp333 (Bk)
open Found.Pnp334 (lv_boundK)
open Found.Pnp337 (Term DNF negT negD len_negT mem_map')
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (renT len_ren)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL)
open Found.Pnp446 (regs)
open Found.Pnp461 (pre)
open Found.Pnp466 (GR)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (sumL)
open Found.Pnp483 (fill_len)
open Found.Pnp491 (RCr)
open Found.Pnp498 (rc_wd)
open Found.Pnp503 (choice_stars)
open Found.Pnp510 (sum_le_len)
open Found.Pnp521 (nrmF nrmF_dist nrmF_vb nrmF_len)
open Found.Pnp522 (vb_app vb_of_inS vb_of_neg vb_negD)
open Found.Pnp523 (rcr_lt0)

/-- The leaves of the branching searches of cntN. -/
def costN (m : Nat) (R : CNF) : LC -> Nat
  | .cnf C => lv (nrmF (R ++ C)) (m + 1) (fun _ => none)
  | .dnf D => lv (nrmF R) (m + 1) (fun _ => none) + lv (nrmF (R ++ negD D)) (m + 1) (fun _ => none)
  | .orL _ => 0
  | .andL _ => 0

theorem nrm_ok (m k : Nat) (F : CNF) (hv : forall c, c ∈ F -> VB m c) (hw : forall c, c ∈ F -> c.length <= k + 1) :
    forall c, c ∈ nrmF F -> Dist c /\ VB m c /\ c.length <= k + 1 :=
  fun c h => ⟨nrmF_dist F c h, nrmF_vb m F hv c h, nrmF_len (k + 1) F hw c h⟩

theorem lv_nrm (m k : Nat) (F : CNF) (hv : forall c, c ∈ F -> VB m c) (hw : forall c, c ∈ F -> c.length <= k + 1) :
    lv (nrmF F) (m + 1) (fun _ => none) <= Bk k m := by
  have h := lv_boundK k (nrmF F) m (nrm_ok m k F hv hw) (m + 1) (fun _ => none)
  rw [free_none] at h
  exact h

theorem wd_app (w : Nat) (R C : CNF) (hR : forall c, c ∈ R -> c.length <= w) (hC : forall c, c ∈ C -> c.length <= w) :
    forall c, c ∈ R ++ C -> c.length <= w :=
  fun c hc => (Found.Pnp520.mem_app' c R C hc).elim (hR c) (hC c)

/-- At most two searches of at most Bk k m leaves. -/
theorem costN_le (m k : Nat) (R : CNF) (hRv : forall c, c ∈ R -> VB m c) (hRw : forall c, c ∈ R -> c.length <= k + 1) :
    forall (b : Bool) (G : LC), Lay 0 b G ->
      AllT (fun u => Cst u /\ InS (fun x => x < m) u /\ u.length <= k + 1) G ->
      costN m R G <= Bk k m + Bk k m
  | true, G, h, hA => by
    obtain ⟨D, e⟩ := h
    rw [e] at hA
    rw [e]
    have hDv : forall t, t ∈ D -> VB m t := fun t ht => vb_of_inS m t (hA D (List.Mem.head _) t ht).2.1
    have hDw : forall c, c ∈ negD D -> c.length <= k + 1 := fun c hc => by
      have ⟨t, ht, ec⟩ := mem_map' negT D c hc
      rw [ec, len_negT]
      exact (hA D (List.Mem.head _) t ht).2.2
    exact Nat.add_le_add (lv_nrm m k R hRv hRw)
      (lv_nrm m k (R ++ negD D) (vb_app m R (negD D) hRv (vb_negD m D hDv)) (wd_app _ R (negD D) hRw hDw))
  | false, G, h, hA => by
    obtain ⟨C, e⟩ := h
    rw [e] at hA
    rw [e]
    have hCv : forall c, c ∈ C -> VB m c := fun c hc =>
      vb_of_neg m c (hA (negD C) (List.Mem.head _) (negT c) (Found.Pnp368.mem_map' negT C c hc)).2.1
    have hCw : forall c, c ∈ C -> c.length <= k + 1 := fun c hc => by
      have h3 := (hA (negD C) (List.Mem.head _) (negT c) (Found.Pnp368.mem_map' negT C c hc)).2.2
      rw [len_negT] at h3
      exact h3
    exact Nat.le_trans (lv_nrm m k (R ++ C) (vb_app m R C hRv hCv) (wd_app _ R C hRw hCw))
      (Nat.le_add_right _ _)

/-- The region CNFs of the last level have width at most k. -/
theorem rcr_wd0 (k : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (x : Choice) :
    forall c, c ∈ RCr k (lvD (pre 1 b f)) x -> c.length <= k := fun c hc => by
  obtain ⟨c0, hc0, e⟩ := mem_map_inv (renT (posL (freesK 0 x.1.1))) _ c hc
  rw [e, len_ren]
  exact rc_wd k hk _ _ _ _ c0 hc0

/-- The leaves of the last level. -/
def cost0 (k d : Nat) (u : List Bool) (b : Bool) (f : LC) : Nat :=
  sumL (fun x => costN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x) (GR k 0 b f x.1.1 (x.1.2, x.2)))
    (grp k (lvD (pre 1 b f)) d u)

theorem cost0_le (k : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (l d : Nat) (hl : Lay 1 b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d) :
    cost0 k d u b f <= (grp k (lvD (pre 1 b f)) d u).length * (Bk k l + Bk k l) := by
  refine sum_le_len _ _ _ (fun x hx => ?_)
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre 1 b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hA := layerA k 0 (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg'
  have hst : stars x.1.1 = l := choice_stars k _ l d u hu x hx
  have hc := costN_le (stars x.1.1) k (RCr k (lvD (pre 1 b f)) x) (rcr_lt0 k b f l d hS u hu x hx)
    (fun c hc => Nat.le_trans (rcr_wd0 k hk b f x c hc) (Nat.le_succ k)) b _ hA.1
    (fun D hD t ht => ⟨(hA.2 D hD t ht).1, (hA.2 D hD t ht).2.1,
      Nat.le_trans (hA.2 D hD t ht).2.2 (Nat.le_succ k)⟩)
  exact Nat.le_trans hc (Nat.le_of_eq (by rw [hst]))

end Found.Pnp526

#print axioms Found.Pnp526.nrm_ok
#print axioms Found.Pnp526.lv_nrm
#print axioms Found.Pnp526.wd_app
#print axioms Found.Pnp526.costN_le
#print axioms Found.Pnp526.rcr_wd0
#print axioms Found.Pnp526.cost0_le
