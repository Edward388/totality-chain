/-
  T330 piece 491. found/Pnp491 -- the next-level circuit of a region, with the region constraints
  inside (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3: after one
  level the count of f is a sum of counts of layered circuits of one level less, on the stars).

  For a choice x = ((v, p), m) of the star set u, RCr x is the region CNF of Pnp488 renamed to the
  stars of v; on the renamed variables it is the region test (rcr_ev). NX x conjoins it into the
  next-level circuit GR of Pnp466 without adding a level (addC when the leaves are CNFs, addD when
  they are DNFs): NX x is layered of depth t + 1 (lay_NX) and its value is GR and the region test
  (nx_ev). Hence, for f layered of depth t + 2 on the variables below l + d,
      #{as in BL (l + d) : f (toF as)} = sum over x in grp u of #{c in BL (stars v) : NX x (toF c)}
  (level_count2).
    * RCr, selC, NX;
    * cnf_free_congr, rcr_ev, sel_ev, sel_lay, nx_ev, lay_NX, level_count2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp489
import found.Pnp490
import found.Pnp467
import found.Pnp337
import found.Pnp339
import found.Pnp365
import found.Pnp366
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp389
import found.Pnp391
import found.Pnp393
import found.Pnp439
import found.Pnp446
import found.Pnp461
import found.Pnp466
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp478
import found.Pnp480
import found.Pnp481
import found.Pnp483
import found.Pnp485
import found.Pnp486
import found.Pnp487
import found.Pnp488

namespace Found.Pnp491

open Found.RootComp (CNF Clause evalCNF evalClause)
open Found.Pnp337 (DNF)
open Found.Pnp339 (vs)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (renD cnf_ren clause_congr)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL extV cons_ext ext_free)
open Found.Pnp439 (BL)
open Found.Pnp446 (regs)
open Found.Pnp461 (kd pre lay_allc)
open Found.Pnp466 (GR)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (cntB sumL)
open Found.Pnp480 (cnt_congr)
open Found.Pnp481 (toF)
open Found.Pnp483 (regT fill_len)
open Found.Pnp485 (sum_congr level_count)
open Found.Pnp486 (regT_eq)
open Found.Pnp487 (addC ev_addC lay_addC)
open Found.Pnp488 (rcAll rc_ev)
open Found.Pnp489 (rc_free)
open Found.Pnp490 (addD ev_addD lay_addD)

/-- The region CNF renamed to the stars. -/
def RCr (k : Nat) (Ds : List DNF) (x : Choice) : CNF :=
  renD (posL (freesK 0 x.1.1)) (rcAll k Ds (get x.1.1) x.1.2 x.2)

/-- Conjoin by the leaf type. -/
def selC (e : Bool) (C : CNF) (t : Nat) (G : LC) : LC :=
  match e with
  | false => addC C G
  | true => addD C (t + 1) G

/-- The next-level circuit of the region x. -/
def NX (k t : Nat) (b : Bool) (f : LC) (x : Choice) : LC :=
  selC (kd (t + 1) b) (RCr k (lvD (pre (t + 2) b f)) x) t (GR k (t + 1) b f x.1.1 (x.1.2, x.2))

theorem cnf_free_congr (a a' : Nat -> Bool) : forall C : CNF, (forall c, c ∈ C -> forall u, u ∈ vs c -> a u = a' u) ->
    evalCNF a C = evalCNF a' C
  | [], _ => rfl
  | c :: C, h => by
    show (evalClause a c && evalCNF a C) = (evalClause a' c && evalCNF a' C)
    rw [clause_congr a a' c (h c (List.Mem.head C)), cnf_free_congr a a' C (fun c' hc' => h c' (List.Mem.tail c hc'))]

theorem rcr_ev (k : Nat) (Ds : List DNF) (d : Nat) (u : List Bool) (x : Choice) (hx : x ∈ grp k Ds d u)
    (c : Nat -> Bool) : evalCNF c (RCr k Ds x) = regT k Ds x (extV x.1.1 c) := by
  obtain ⟨bs, _, ex, hreg⟩ := mem_grp k Ds d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k Ds (get x.1.1) := by rw [ex]; exact hreg
  have hfree := rc_free k Ds (get x.1.1) (x.1.2, x.2) hreg'
  rw [regT_eq k Ds d u x hx (extV x.1.1 c) (cons_ext x.1.1 c), ← rc_ev k (extV x.1.1 c) Ds (get x.1.1) x.1.2 x.2]
  show evalCNF c (renD (posL (freesK 0 x.1.1)) (rcAll k Ds (get x.1.1) x.1.2 x.2)) = _
  rw [cnf_ren]
  exact cnf_free_congr _ _ _ (fun cl hcl w hw => (ext_free x.1.1 c w (hfree cl hcl w hw)).symm)

theorem sel_ev (a : Nat -> Bool) (C : CNF) (t : Nat) (b : Bool) (G : LC) (hG : Lay (t + 1) b G) :
    evC a (selC (kd (t + 1) b) C t G) = (evC a G && evalCNF a C) := by
  cases e : kd (t + 1) b with
  | false => exact ev_addC a C G (lay_allc (t + 1) b G hG e)
  | true => exact ev_addD a C t b G hG e

theorem sel_lay (C : CNF) (t : Nat) (b : Bool) (G : LC) (hG : Lay (t + 1) b G) :
    Lay (t + 1) b (selC (kd (t + 1) b) C t G) := by
  cases e : kd (t + 1) b with
  | false => exact lay_addC C (t + 1) b G hG
  | true => exact lay_addD C t b G hG e

theorem lay_GR (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) : Lay (t + 1) b (GR k (t + 1) b f x.1.1 (x.1.2, x.2)) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  exact (layerA k (t + 1) (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg').1

theorem lay_NX (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) : Lay (t + 1) b (NX k t b f x) :=
  sel_lay _ t b _ (lay_GR k t b f l d hl hS u hu x hx)

theorem nx_ev (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) (c : Nat -> Bool) :
    evC c (NX k t b f x) =
      (evC c (GR k (t + 1) b f x.1.1 (x.1.2, x.2)) && regT k (lvD (pre (t + 2) b f)) x (extV x.1.1 c)) := by
  rw [← rcr_ev k (lvD (pre (t + 2) b f)) d u x hx c]
  exact sel_ev c _ t b _ (lay_GR k t b f l d hl hS u hu x hx)

/-- One level: the count of f is the sum of the counts of the next-level circuits. -/
theorem level_count2 (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d) :
    cntB (fun a => evC a f) ((BL (l + d)).map toF) =
      sumL (fun x => cntB (fun c => evC (toF c) (NX k t b f x)) (BL (stars x.1.1)))
        (grp k (lvD (pre (t + 2) b f)) d u) :=
  (level_count k (t + 1) b f l d hl hS u hu).trans
    (sum_congr _ _ _ (fun x hx => cnt_congr _ _ _ (fun c _ => (nx_ev k t b f l d hl hS u hu x hx (toF c)).symm)))

end Found.Pnp491

#print axioms Found.Pnp491.cnf_free_congr
#print axioms Found.Pnp491.rcr_ev
#print axioms Found.Pnp491.sel_ev
#print axioms Found.Pnp491.sel_lay
#print axioms Found.Pnp491.lay_GR
#print axioms Found.Pnp491.lay_NX
#print axioms Found.Pnp491.nx_ev
#print axioms Found.Pnp491.level_count2
