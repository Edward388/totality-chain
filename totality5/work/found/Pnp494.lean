/-
  T330 piece 494. found/Pnp494 -- the next-level circuit lives on the stars (route W, algorithmic
  side: Impagliazzo, Matthews and Paturi 2012, Section 3; the next level counts over the free
  variables only).

  For f layered of depth t + 2 on the variables below l + d and a choice x = ((v, p), m) of a star
  set, every variable of the renamed region CNF is below stars v (rcr_lt), and so every leaf term of
  the next-level circuit NX x has its variables below stars v (nx_inS).
    * mem_vs, rcr_lt, nx_inS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp491
import found.Pnp492
import found.Pnp493
import found.Pnp337
import found.Pnp339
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
import found.Pnp446
import found.Pnp461
import found.Pnp465
import found.Pnp467
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp483
import found.Pnp485
import found.Pnp488
import found.Pnp489

namespace Found.Pnp494

open Found.RootComp (CNF Clause Lit)
open Found.Pnp337 (Term DNF negT)
open Found.Pnp339 (vs)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT vs_negT)
open Found.Pnp389 (renT renD vs_ren)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL freesK_len freesK_mem posL_lt)
open Found.Pnp446 (regs)
open Found.Pnp461 (kd pre)
open Found.Pnp465 (allT_mono)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp483 (fill_len)
open Found.Pnp485 (pre_inS)
open Found.Pnp488 (rcAll)
open Found.Pnp489 (rc_free)
open Found.Pnp491 (RCr selC NX)
open Found.Pnp492 (rc_in)
open Found.Pnp493 (allT_addC allT_addD)

theorem mem_vs : forall (c : Term) (l : Lit), l ∈ c -> l.2 ∈ vs c
  | [], _, h => nomatch h
  | x :: c, l, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (mem_vs c l h')

/-- The renamed region CNF is on the stars. -/
theorem rcr_lt (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hS : AllT (InS (fun x => x < l + d)) f)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    forall c, c ∈ RCr k (lvD (pre (t + 2) b f)) x -> forall w, w ∈ vs c -> w < stars x.1.1 := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hfree := rc_free k _ (get x.1.1) (x.1.2, x.2) hreg'
  have hin := rc_in (fun w => w < l + d) k _ (pre_inS _ (t + 2) b f hS) (get x.1.1) (x.1.2, x.2) hreg'
  intro c hc w hw
  obtain ⟨c0, hc0, e⟩ := mem_map_inv (renT (posL (freesK 0 x.1.1))) _ c hc
  rw [e, vs_ren] at hw
  obtain ⟨w0, hw0, ew⟩ := mem_map_inv _ (vs c0) w hw
  have hm : 0 + w0 ∈ freesK 0 x.1.1 :=
    freesK_mem 0 x.1.1 w0 (hfree c0 hc0 w0 hw0) (by rw [hvl]; exact hin c0 hc0 w0 hw0)
  rw [Nat.zero_add] at hm
  rw [ew, ← freesK_len 0 x.1.1]
  exact posL_lt (freesK 0 x.1.1) w0 hm

/-- Every leaf term of the next-level circuit is on the stars. -/
theorem nx_inS (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    AllT (InS (fun w => w < stars x.1.1)) (NX k t b f x) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hG := allT_mono _ (InS (fun w => w < stars x.1.1)) (fun s hs => hs.2.1) _
    (layerA k (t + 1) (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg').2
  have hr := rcr_lt k t b f l d hS u hu x hx
  show AllT (InS (fun w => w < stars x.1.1))
    (selC (kd (t + 1) b) (RCr k (lvD (pre (t + 2) b f)) x) t
      (Found.Pnp466.GR k (t + 1) b f x.1.1 (x.1.2, x.2)))
  cases kd (t + 1) b with
  | false =>
    exact allT_addC _ _ (fun c hc w hw => by rw [vs_negT] at hw; exact hr c hc w hw) _ hG
  | true =>
    exact allT_addD _ _ (fun c hc lt hl' w hw => by
      have e : w = lt.2 := by
        cases Found.Pnp115.mem_cons_cases hw with
        | inl e' => exact e'
        | inr h' => exact nomatch (h' : w ∈ ([] : List Nat))
      rw [e]
      exact hr c hc lt.2 (mem_vs c lt hl')) (t + 1) _ hG

end Found.Pnp494

#print axioms Found.Pnp494.mem_vs
#print axioms Found.Pnp494.rcr_lt
#print axioms Found.Pnp494.nx_inS
