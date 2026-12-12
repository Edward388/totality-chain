/-
  T330 piece 541. found/Pnp541 -- the counting algorithm with the region constraints carried beside
  the circuit (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3).

  cntR keeps the circuit GR of each region (no new leaves, Pnp468.lv_GR) and collects the region
  CNFs in R: at depth t + 1 it sums over the choices of the star set S t b n f of the counts of
  (GR, RCr x ++ rsC v R) on the stars; at the last level each region is counted by branching
  (Pnp522.cntN). For a layered circuit f of depth t + 1 on the variables below n and a CNF R on
  them, cntR returns the number of satisfying assignments of f and R (cntR_count).
    * rcr_vb, cR_vb, gr_inS, cntR, base_one, cntR_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp540

namespace Found.Pnp541

open Found.RootComp (CNF Clause evalCNF)
open Found.Pnp328 (VB)
open Found.Pnp339 (vs)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (renT vs_ren)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL freesK_len freesK_mem posL_lt)
open Found.Pnp439 (BL)
open Found.Pnp446 (regs)
open Found.Pnp461 (pre)
open Found.Pnp465 (allT_mono)
open Found.Pnp466 (GR)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (cntB sumL)
open Found.Pnp480 (cnt_congr)
open Found.Pnp481 (toF)
open Found.Pnp483 (fill_len)
open Found.Pnp485 (pre_inS sum_congr)
open Found.Pnp489 (rc_free)
open Found.Pnp491 (RCr lay_GR)
open Found.Pnp492 (rc_in)
open Found.Pnp506 (resp_evC)
open Found.Pnp507 (cnt_cmp)
open Found.Pnp522 (cntN)
open Found.Pnp523 (resp_and and_comm' leaf_vb)
open Found.Pnp539 (rsC rs_vb)
open Found.Pnp540 (level_countR)

/-- The renamed region CNF of any level is on the stars. -/
theorem rcr_vb (k j : Nat) (b : Bool) (f : LC) (l d : Nat) (hS : AllT (InS (fun x => x < l + d)) f)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre j b f)) d u) :
    forall c, c ∈ RCr k (lvD (pre j b f)) x -> VB (stars x.1.1) c := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre j b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hfree := rc_free k _ (get x.1.1) (x.1.2, x.2) hreg'
  have hin := rc_in (fun w => w < l + d) k _ (pre_inS _ j b f hS) (get x.1.1) (x.1.2, x.2) hreg'
  intro c hc lt hlt
  have hw : lt.2 ∈ vs c := Found.Pnp494.mem_vs c lt hlt
  obtain ⟨c0, hc0, e⟩ := mem_map_inv (renT (posL (freesK 0 x.1.1))) _ c hc
  rw [e, vs_ren] at hw
  obtain ⟨w0, hw0, ew⟩ := mem_map_inv _ (vs c0) lt.2 hw
  have hm : 0 + w0 ∈ freesK 0 x.1.1 :=
    freesK_mem 0 x.1.1 w0 (hfree c0 hc0 w0 hw0) (by rw [hvl]; exact hin c0 hc0 w0 hw0)
  rw [Nat.zero_add] at hm
  rw [ew, ← freesK_len 0 x.1.1]
  exact posL_lt (freesK 0 x.1.1) w0 hm

/-- The constraints of the next level are on the stars. -/
theorem cR_vb (k j : Nat) (b : Bool) (f : LC) (R : CNF) (l d : Nat) (hS : AllT (InS (fun x => x < l + d)) f)
    (hR : forall c, c ∈ R -> VB (l + d) c)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre j b f)) d u) :
    forall c, c ∈ RCr k (lvD (pre j b f)) x ++ rsC x.1.1 R -> VB (stars x.1.1) c := by
  obtain ⟨bs, hbs, ex, _⟩ := mem_grp k _ d u x hx
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hR' : forall c, c ∈ R -> VB x.1.1.length c := by rw [hvl]; exact hR
  exact fun c hc => (Found.Pnp520.mem_app' c _ _ hc).elim (rcr_vb k j b f l d hS u hu x hx c)
    (rs_vb x.1.1 R hR' c)

/-- The circuit of a region is on the stars. -/
theorem gr_inS (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 1) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 1) b f)) d u) :
    AllT (InS (fun w => w < stars x.1.1)) (GR k t b f x.1.1 (x.1.2, x.2)) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 1) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  exact allT_mono _ (InS (fun w => w < stars x.1.1)) (fun s hs => hs.2.1) _
    (layerA k t (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg').2

/-- The counting algorithm with the constraints R beside the circuit. -/
def cntR (k : Nat) (D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool)
    (S0 : Bool -> Nat -> LC -> List Bool) : Nat -> Bool -> LC -> CNF -> Nat -> Nat
  | 0, b, f, R, n => sumL (fun x => cntN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R)
      (GR k 0 b f x.1.1 (x.1.2, x.2))) (grp k (lvD (pre 1 b f)) (D n) (S0 b n f))
  | t + 1, b, f, R, n => sumL (fun x => cntR k D S S0 t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
      (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f))

/-- One region of the last level. -/
theorem base_one (k : Nat) (b : Bool) (f : LC) (R : CNF) (l d : Nat) (hl : Lay 1 b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (hR : forall c, c ∈ R -> VB (l + d) c)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre 1 b f)) d u) :
    cntN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R) (GR k 0 b f x.1.1 (x.1.2, x.2)) =
      cntB (fun c => evC (toF c) (GR k 0 b f x.1.1 (x.1.2, x.2)) &&
        evalCNF (toF c) (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R)) (BL (stars x.1.1)) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre 1 b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hA := layerA k 0 (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg'
  rw [leaf_vb (stars x.1.1) k _ (cR_vb k 1 b f R l d hS hR u hu x hx) b _ hA.1 hA.2]
  have hc := cnt_cmp (fun a => evalCNF a (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R) &&
      evC a (GR k 0 b f x.1.1 (x.1.2, x.2)))
    (resp_and _ _ (resp_evC (.cnf (RCr k (lvD (pre 1 b f)) x ++ rsC x.1.1 R))) (resp_evC _)) (stars x.1.1)
  rw [<- hc]
  exact cnt_congr _ _ _ (fun c _ => and_comm' _ _)

/-- The algorithm counts the satisfying assignments of f and R. -/
theorem cntR_count (k : Nat) (L D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool)
    (S0 : Bool -> Nat -> LC -> List Bool) (hLD : forall n, L n + D n = n)
    (hS : forall t b n f, S t b n f ∈ UM (L n) (D n)) (hS0 : forall b n f, S0 b n f ∈ UM (L n) (D n)) :
    forall (t : Nat) (b : Bool) (f : LC) (R : CNF) (n : Nat), Lay (t + 1) b f ->
      AllT (InS (fun x => x < n)) f -> (forall c, c ∈ R -> VB n c) ->
      cntR k D S S0 t b f R n = cntB (fun a => evC a f && evalCNF a R) ((BL n).map toF)
  | 0, b, f, R, n, hl, hI, hR => by
    have e := hLD n
    have hI' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hI
    have hR' : forall c, c ∈ R -> VB (L n + D n) c := by rw [e]; exact hR
    have h0 := level_countR k 0 b f R (L n) (D n) hl hI' hR' (S0 b n f) (hS0 b n f)
    rw [e] at h0
    rw [h0]
    exact sum_congr _ _ _ (fun x hx => base_one k b f R (L n) (D n) hl hI' hR' (S0 b n f) (hS0 b n f) x hx)
  | t + 1, b, f, R, n, hl, hI, hR => by
    have e := hLD n
    have hI' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hI
    have hR' : forall c, c ∈ R -> VB (L n + D n) c := by rw [e]; exact hR
    have h2 := level_countR k (t + 1) b f R (L n) (D n) hl hI' hR' (S t b n f) (hS t b n f)
    rw [e] at h2
    rw [h2]
    show sumL (fun x => cntR k D S S0 t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
        (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f)) = _
    exact sum_congr _ _ _ (fun x hx =>
      (cntR_count k L D S S0 hLD hS hS0 t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
        (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1)
        (lay_GR k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f) x hx)
        (gr_inS k (t + 1) b f (L n) (D n) hl hI' (S t b n f) (hS t b n f) x hx)
        (cR_vb k (t + 2) b f R (L n) (D n) hI' hR' (S t b n f) (hS t b n f) x hx)).trans
      (Found.Pnp480.cnt_map _ toF _))

end Found.Pnp541

#print axioms Found.Pnp541.rcr_vb
#print axioms Found.Pnp541.cR_vb
#print axioms Found.Pnp541.gr_inS
#print axioms Found.Pnp541.base_one
#print axioms Found.Pnp541.cntR_count
