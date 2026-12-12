/-
  T330 piece 523. found/Pnp523 -- the last level: a circuit of one layer above its bottom formulas
  counted by the branching search on the regions of one star set (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3; after the last restriction each region is a
  region CNF and one bottom formula on the stars).

  For f layered of depth 1 (an OR of CNFs or an AND of DNFs) on the variables below l + d and a star
  set u, each choice x of u gives the region CNF RCr x (on the stars, rcr_lt0) and the bottom
  formula GR k 0 x (one CNF or one DNF on the stars, Pnp467.layerA), and
      cnt0 = sum over x of cntN (stars x) (RCr x) (GR k 0 x) = #{as : f (toF as)}      (cnt0_count),
  from Pnp485.level_count at depth 0, Pnp491.rcr_ev and Pnp522.cntN_cnf, cntN_dnf.
    * rcr_lt0, resp_and, and_comm', leaf_vb, cnt0, cnt0_one, cnt0_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp522

namespace Found.Pnp523

open Found.RootComp (CNF Clause Lit evalCNF)
open Found.Pnp328 (VB)
open Found.Pnp335 (Resp cmp)
open Found.Pnp337 (Term DNF negT)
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
open Found.Pnp393 (freesK posL freesK_len freesK_mem posL_lt extV)
open Found.Pnp439 (BL)
open Found.Pnp446 (regs)
open Found.Pnp461 (pre)
open Found.Pnp466 (GR)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (cntB sumL)
open Found.Pnp480 (cnt_congr)
open Found.Pnp481 (toF)
open Found.Pnp483 (regT fill_len)
open Found.Pnp485 (pre_inS sum_congr level_count)
open Found.Pnp489 (rc_free)
open Found.Pnp491 (RCr rcr_ev)
open Found.Pnp492 (rc_in)
open Found.Pnp506 (resp_evC)
open Found.Pnp507 (cnt_cmp)
open Found.Pnp522 (cntN cntN_cnf cntN_dnf vb_of_inS vb_of_neg)

/-- The renamed region CNF of the last level is on the stars. -/
theorem rcr_lt0 (k : Nat) (b : Bool) (f : LC) (l d : Nat) (hS : AllT (InS (fun x => x < l + d)) f)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre 1 b f)) d u) :
    forall c, c ∈ RCr k (lvD (pre 1 b f)) x -> VB (stars x.1.1) c := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre 1 b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hfree := rc_free k _ (get x.1.1) (x.1.2, x.2) hreg'
  have hin := rc_in (fun w => w < l + d) k _ (pre_inS _ 1 b f hS) (get x.1.1) (x.1.2, x.2) hreg'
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

theorem resp_and (P Q : (Nat -> Bool) -> Bool) (hP : Resp P) (hQ : Resp Q) : Resp (fun a => P a && Q a) :=
  fun a a' h => by
    show (P a && Q a) = (P a' && Q a')
    rw [hP a a' h, hQ a a' h]

theorem and_comm' : forall x y : Bool, (x && y) = (y && x)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- The count of one region: a bottom formula on the stars, as a CNF or a DNF. -/
theorem leaf_vb (m k : Nat) (R : CNF) (hR : forall c, c ∈ R -> VB m c) :
    forall (b : Bool) (G : LC), Lay 0 b G ->
      AllT (fun u => Found.Pnp350.Cst u /\ InS (fun x => x < m) u /\ u.length <= k) G ->
      cntN m R G = cmp (fun a => evalCNF a R && evC a G) m (fun _ => none)
  | true, G, h, hA => by
    obtain ⟨D, e⟩ := h
    rw [e] at hA
    rw [e]
    exact cntN_dnf m R D hR (fun t ht => vb_of_inS m t (hA D (List.Mem.head _) t ht).2.1)
  | false, G, h, hA => by
    obtain ⟨C, e⟩ := h
    rw [e] at hA
    rw [e]
    exact cntN_cnf m R C hR (fun c hc =>
      vb_of_neg m c (hA (Found.Pnp337.negD C) (List.Mem.head _) (negT c)
        (Found.Pnp368.mem_map' negT C c hc)).2.1)

/-- The base count over the choices of the star set u. -/
def cnt0 (k d : Nat) (u : List Bool) (b : Bool) (f : LC) : Nat :=
  sumL (fun x => cntN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x) (GR k 0 b f x.1.1 (x.1.2, x.2)))
    (grp k (lvD (pre 1 b f)) d u)

/-- One region. -/
theorem cnt0_one (k : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay 1 b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre 1 b f)) d u) :
    cntN (stars x.1.1) (RCr k (lvD (pre 1 b f)) x) (GR k 0 b f x.1.1 (x.1.2, x.2)) =
      cntB (fun c => evC (toF c) (GR k 0 b f x.1.1 (x.1.2, x.2)) &&
        regT k (lvD (pre 1 b f)) x (extV x.1.1 (toF c))) (BL (stars x.1.1)) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre 1 b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hA := layerA k 0 (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg'
  rw [leaf_vb (stars x.1.1) k _ (rcr_lt0 k b f l d hS u hu x hx) b _ hA.1 hA.2]
  have hc := cnt_cmp (fun a => evalCNF a (RCr k (lvD (pre 1 b f)) x) && evC a (GR k 0 b f x.1.1 (x.1.2, x.2)))
    (resp_and _ _ (resp_evC (.cnf (RCr k (lvD (pre 1 b f)) x))) (resp_evC _)) (stars x.1.1)
  rw [<- hc]
  exact cnt_congr _ _ _ (fun c _ => by
    show (evalCNF (toF c) (RCr k (lvD (pre 1 b f)) x) && evC (toF c) (GR k 0 b f x.1.1 (x.1.2, x.2))) = _
    rw [rcr_ev k (lvD (pre 1 b f)) d u x hx (toF c), and_comm'])

/-- The base count is the number of satisfying assignments. -/
theorem cnt0_count (k : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay 1 b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d) :
    cnt0 k d u b f = cntB (fun a => evC a f) ((BL (l + d)).map toF) :=
  (sum_congr _ _ _ (fun x hx => cnt0_one k b f l d hl hS u hu x hx)).trans
    (level_count k 0 b f l d hl hS u hu).symm

end Found.Pnp523

#print axioms Found.Pnp523.rcr_lt0
#print axioms Found.Pnp523.resp_and
#print axioms Found.Pnp523.and_comm'
#print axioms Found.Pnp523.leaf_vb
#print axioms Found.Pnp523.cnt0_one
#print axioms Found.Pnp523.cnt0_count
