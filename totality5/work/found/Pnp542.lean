/-
  T330 piece 542. found/Pnp542 -- the work of the counting algorithm with the region constraints
  beside the circuit: the leaf bound does not grow (route W, algorithmic side: Impagliazzo, Matthews
  and Paturi 2012, Section 3).

  InvR t b f R n M: f is layered of depth t + 1 with consistent leaf terms of width at most k on the
  variables below n and at most M leaf DNFs, and R is a CNF of width at most k on the same
  variables. Each region keeps InvR with the same M on its stars (grR_step; Pnp468.lv_GR,
  Pnp498.rc_wd, Pnp539.rs_len). With the conditions GdR along the calls (the leaf bound M at every
  call) the work workR of Pnp541.cntR is at most wbP t n of Pnp533 (work_leR).
    * rcr_wdJ, InvR, grR_step, workR, cost0R_le, GdR, work_leR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp541

namespace Found.Pnp542

open Found.RootComp (CNF Clause)
open Found.Pnp328 (VB)
open Found.Pnp333 (Bk)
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
open Found.Pnp468 (lv_GR)
open Found.Pnp469 (Choice Ok)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (sumL)
open Found.Pnp483 (fill_len)
open Found.Pnp491 (RCr)
open Found.Pnp498 (rc_wd)
open Found.Pnp503 (choice_stars ok_inS)
open Found.Pnp510 (sum_le_len)
open Found.Pnp525 (selG selG_mem)
open Found.Pnp526 (costN costN_le wd_app)
open Found.Pnp527 (selS sel0)
open Found.Pnp532 (selG_grpP)
open Found.Pnp533 (Cnd wbP)
open Found.Pnp539 (rsC rs_len)
open Found.Pnp541 (cR_vb)

/-- The renamed region CNF of any level has width at most k. -/
theorem rcr_wdJ (k : Nat) (hk : 1 <= k) (j : Nat) (b : Bool) (f : LC) (x : Choice) :
    forall c, c ∈ RCr k (lvD (pre j b f)) x -> c.length <= k := fun c hc => by
  obtain ⟨c0, hc0, e⟩ := mem_map_inv (renT (posL (freesK 0 x.1.1))) _ c hc
  rw [e, len_ren]
  exact rc_wd k hk _ _ _ _ c0 hc0

/-- The invariant with the constraints. -/
def InvR (k t : Nat) (b : Bool) (f : LC) (R : CNF) (n M : Nat) : Prop :=
  Lay (t + 1) b f /\ AllT (Ok n k) f /\ (lvD f).length <= M /\ (forall c, c ∈ R -> VB n c) /\
    (forall c, c ∈ R -> c.length <= k)

/-- Each region keeps the invariant with the same leaf bound. -/
theorem grR_step (k t : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (R : CNF) (l d M : Nat) (hl : Lay (t + 2) b f)
    (hO : AllT (Ok (l + d) k) f) (hM : (lvD f).length <= M) (hRv : forall c, c ∈ R -> VB (l + d) c)
    (hRw : forall c, c ∈ R -> c.length <= k) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    InvR k t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2)) (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) l M := by
  have hS := ok_inS _ _ f hO
  have hst : stars x.1.1 = l := choice_stars k _ l d u hu x hx
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hA := layerA k (t + 1) (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg'
  refine ⟨hA.1, ?_, Nat.le_trans (lv_GR k (t + 1) b f hl x.1.1 (x.1.2, x.2) hreg') hM, ?_,
    wd_app k _ _ (rcr_wdJ k hk (t + 2) b f x) (rs_len x.1.1 k R hRw)⟩
  · rw [<- hst]; exact hA.2
  · rw [<- hst]; exact cR_vb k (t + 2) b f R l d hS hRv u hu x hx

/-- The leaves visited by cntR. -/
def workR (k : Nat) (D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool)
    (S0 : Bool -> Nat -> LC -> List Bool) : Nat -> Bool -> LC -> CNF -> Nat -> Nat
  | 0, b, f, R, n => sumL (fun x => costN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R)
      (GR k 0 b f x.1.1 (x.1.2, x.2))) (grp k (lvD (pre 1 b f)) (D n) (S0 b n f))
  | t + 1, b, f, R, n => sumL (fun x => workR k D S S0 t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
      (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f))

theorem cost0R_le (k : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (R : CNF) (l d : Nat) (hl : Lay 1 b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (hRv : forall c, c ∈ R -> VB (l + d) c)
    (hRw : forall c, c ∈ R -> c.length <= k) (u : List Bool) (hu : u ∈ UM l d) :
    sumL (fun x => costN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R)
      (GR k 0 b f x.1.1 (x.1.2, x.2))) (grp k (lvD (pre 1 b f)) d u) <=
      (grp k (lvD (pre 1 b f)) d u).length * (Bk k l + Bk k l) := by
  refine sum_le_len _ _ _ (fun x hx => ?_)
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre 1 b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hA := layerA k 0 (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg'
  have hst : stars x.1.1 = l := choice_stars k _ l d u hu x hx
  have hc := costN_le (stars x.1.1) k (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R)
    (cR_vb k 1 b f R l d hS hRv u hu x hx)
    (fun c hc => Nat.le_trans (wd_app k _ _ (rcr_wdJ k hk 1 b f x) (rs_len x.1.1 k R hRw) c hc) (Nat.le_succ k))
    b _ hA.1
    (fun D hD t ht => ⟨(hA.2 D hD t ht).1, (hA.2 D hD t ht).2.1,
      Nat.le_trans (hA.2 D hD t ht).2.2 (Nat.le_succ k)⟩)
  exact Nat.le_trans hc (Nat.le_of_eq (by rw [hst]))

/-- The conditions along the calls, with the same leaf bound at every call. -/
def GdR (k : Nat) (L D : Nat -> Nat) : Nat -> Nat -> Nat -> Prop
  | 0, n, M => Cnd k L D n M
  | t + 1, n, M => Cnd k L D n M /\ GdR k L D t (L n) M

theorem work_leR (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (R : CNF) (n M : Nat), InvR k t b f R n M -> GdR k L D t n M ->
      workR k D (selS k L D) (sel0 k L D) t b f R n <= wbP k L D t n
  | 0, b, f, R, n, M, h, hg => by
    obtain ⟨hLD, hA, h2⟩ := (hg : Cnd k L D n M)
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD]; exact h.2.1
    have hRv' : forall c, c ∈ R -> VB (L n + D n) c := by rw [hLD]; exact h.2.2.2.1
    have hg2 := selG_grpP k L D 1 b n f M hLD h.2.1 h.2.2.1 hA h2
    exact Nat.le_trans
      (cost0R_le k hk b f R (L n) (D n) h.1 (ok_inS _ _ f hO') hRv' h.2.2.2.2 _ (selG_mem k L D 1 b n f))
      (Found.Pnp500.mul_mono _ _ hg2 _)
  | t + 1, b, f, R, n, M, h, hg => by
    obtain ⟨hLD, hA, h2⟩ := hg.1
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD]; exact h.2.1
    have hRv' : forall c, c ∈ R -> VB (L n + D n) c := by rw [hLD]; exact h.2.2.2.1
    have hu := selG_mem k L D (t + 2) b n f
    have hg2 := selG_grpP k L D (t + 2) b n f M hLD h.2.1 h.2.2.1 hA h2
    show sumL (fun x => workR k D (selS k L D) (sel0 k L D) t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
        (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1))
        (grp k (lvD (pre (t + 2) b f)) (D n) (selG k L D (t + 2) b n f)) <=
      (2 * 2 ^ (D n)) * wbP k L D t (L n)
    refine Nat.le_trans (sum_le_len _ (wbP k L D t (L n)) _ (fun x hx => ?_))
      (Found.Pnp500.mul_mono _ _ hg2 _)
    have hs := grR_step k t hk b f R (L n) (D n) M h.1 hO' h.2.2.1 hRv' h.2.2.2.2 _ hu x hx
    rw [choice_stars k _ (L n) (D n) _ hu x hx]
    exact work_leR k hk L D t b _ _ (L n) M hs hg.2

end Found.Pnp542

#print axioms Found.Pnp542.rcr_wdJ
#print axioms Found.Pnp542.grR_step
#print axioms Found.Pnp542.cost0R_le
#print axioms Found.Pnp542.work_leR
