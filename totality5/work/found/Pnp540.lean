/-
  T330 piece 540. found/Pnp540 -- one level of the counting algorithm with the region constraints
  carried beside the circuit (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Section 3).

  For a layered circuit f of depth t + 1 and a CNF R, both on the variables below l + d, and a star
  set u in UM l d,
      #{as : f and R at toF as}
        = sum over x in grp k Ds d u of #{c in BL (stars v) : GR x (toF c) and (RCr x ++ rsC v R) (toF c)}
  (level_countR): the next level keeps the circuit GR of Pnp466, which has no more leaves than f
  (Pnp468.lv_GR), and adds the region CNF and the restriction of R (Pnp539) to the constraints.
    * clause_congrV, cnf_congrV, level_countR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp539

namespace Found.Pnp540

open Found.RootComp (Clause CNF evalLit evalClause evalCNF)
open Found.Pnp328 (VB)
open Found.Pnp339 (vs)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (evC_congr)
open Found.Pnp391 (InS)
open Found.Pnp393 (extV cons_ext)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp465 (allT_mono)
open Found.Pnp466 (GR layerR)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (cntB sumL)
open Found.Pnp479 (count_split)
open Found.Pnp480 (cnt_congr)
open Found.Pnp481 (toF)
open Found.Pnp482 (toF_extL)
open Found.Pnp483 (regT region_cnt fill_len)
open Found.Pnp484 (regT_congr)
open Found.Pnp485 (sum_congr pre_inS inReg_of_regT)
open Found.Pnp491 (RCr rcr_ev)
open Found.Pnp520 (evalCNF_app)
open Found.Pnp539 (rsC rs_ev lit_fix)

theorem clause_congrV (a a' : Nat -> Bool) : forall c : Clause, (forall l, l ∈ c -> a l.2 = a' l.2) ->
    evalClause a c = evalClause a' c
  | [], _ => rfl
  | l :: c, h => by
    show (evalLit a l || evalClause a c) = (evalLit a' l || evalClause a' c)
    rw [lit_fix a (a' l.2) l (h l (List.Mem.head _)), lit_fix a' (a' l.2) l rfl,
      clause_congrV a a' c (fun l' h' => h l' (List.Mem.tail _ h'))]

theorem cnf_congrV (a a' : Nat -> Bool) : forall R : CNF, (forall c, c ∈ R -> forall l, l ∈ c -> a l.2 = a' l.2) ->
    evalCNF a R = evalCNF a' R
  | [], _ => rfl
  | c :: R, h => by
    show (evalClause a c && evalCNF a R) = (evalClause a' c && evalCNF a' R)
    rw [clause_congrV a a' c (h c (List.Mem.head _)),
      cnf_congrV a a' R (fun c' h' => h c' (List.Mem.tail _ h'))]

/-- One level with the constraints R carried beside the circuit. -/
theorem level_countR (k t : Nat) (b : Bool) (f : LC) (R : CNF) (l d : Nat) (hl : Lay (t + 1) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (hR : forall c, c ∈ R -> VB (l + d) c)
    (u : List Bool) (hu : u ∈ UM l d) :
    cntB (fun a => evC a f && evalCNF a R) ((BL (l + d)).map toF) =
      sumL (fun x => cntB (fun c => evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) &&
        evalCNF (toF c) (RCr k (lvD (pre (t + 1) b f)) x ++ rsC x.1.1 R)) (BL (stars x.1.1)))
        (grp k (lvD (pre (t + 1) b f)) d u) := by
  refine (count_split k (lvD (pre (t + 1) b f)) l d u hu (fun a => evC a f && evalCNF a R) _).symm.trans
    (sum_congr _ _ _ (fun x hx => ?_))
  obtain ⟨bs, hbs, ex, _⟩ := mem_grp k _ d u x hx
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  refine (region_cnt k _ l d u hu x hx (fun a => evC a f && evalCNF a R)).trans ?_
  refine cnt_congr _ _ _ (fun c _ => ?_)
  have hag : forall w, w < l + d -> toF (Found.Pnp480.extL x.1.1 c) w = extV x.1.1 (toF c) w :=
    fun w hw => toF_extL x.1.1 c w (by rw [hvl]; exact hw)
  have hD : forall D, D ∈ lvD (pre (t + 1) b f) -> forall s, s ∈ D -> forall w, w ∈ vs s -> w < l + d :=
    pre_inS _ (t + 1) b f hS
  have er := regT_congr k (fun w => w < l + d) _ _ hag _ hD x
  have ev : evC (toF (Found.Pnp480.extL x.1.1 c)) f = evC (extV x.1.1 (toF c)) f :=
    evC_congr _ _ f (allT_mono _ _ (fun s hs w hw => hag w (hs w hw)) f hS)
  have eR : evalCNF (toF (Found.Pnp480.extL x.1.1 c)) R = evalCNF (extV x.1.1 (toF c)) R :=
    cnf_congrV _ _ R (fun cl hcl lt hlt => hag lt.2 (hR cl hcl lt hlt))
  show ((evC (toF (Found.Pnp480.extL x.1.1 c)) f && evalCNF (toF (Found.Pnp480.extL x.1.1 c)) R) &&
      regT k (lvD (pre (t + 1) b f)) x (toF (Found.Pnp480.extL x.1.1 c))) =
    (evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) &&
      evalCNF (toF c) (RCr k (lvD (pre (t + 1) b f)) x ++ rsC x.1.1 R))
  rw [er, ev, eR, evalCNF_app, rcr_ev k _ d u x hx (toF c), rs_ev]
  cases et : regT k (lvD (pre (t + 1) b f)) x (extV x.1.1 (toF c)) with
  | false =>
    cases evC (extV x.1.1 (toF c)) f <;> cases evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) <;>
      cases evalCNF (extV x.1.1 (toF c)) R <;> rfl
  | true =>
    have hr := inReg_of_regT k _ x (extV x.1.1 (toF c)) (cons_ext x.1.1 (toF c)) et
    have h3 := (layerR k t (l + d) b f x.1.1 hvl hl hS (toF c) (x.1.2, x.2) hr).2.2
    rw [h3]
    cases evC (extV x.1.1 (toF c)) f <;> cases evalCNF (extV x.1.1 (toF c)) R <;> rfl

end Found.Pnp540

#print axioms Found.Pnp540.clause_congrV
#print axioms Found.Pnp540.cnf_congrV
#print axioms Found.Pnp540.level_countR
