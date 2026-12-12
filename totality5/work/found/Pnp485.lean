/-
  T330 piece 485. found/Pnp485 -- one level of the counting algorithm (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3: the number of satisfying assignments of a
  layered circuit is the sum, over the regions of one star set, of the counts of the next-level
  circuits on the free variables restricted to the region).

  Let f be a layered circuit of depth t + 1 on the variables below l + d, Ds the leaf DNFs of
  pre (t + 1) b f and u a star set in UM l d. Then
      #{as in BL (l + d) : f (toF as)}
        = sum over x = ((v, p), m) in grp k Ds d u of
            #{c in BL (stars v) : GR k t b f v (p, m) (toF c) and regT x (extV v (toF c))}
  (level_count), where GR of Pnp466 is a layered circuit of depth t on the stars of v (layerR).
    * sum_congr, pre_inS, inReg_of_regT, cnt_region, level_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp484
import found.Pnp482
import found.Pnp466
import found.Pnp329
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
import found.Pnp449
import found.Pnp451
import found.Pnp454
import found.Pnp461
import found.Pnp465
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp478
import found.Pnp479
import found.Pnp480
import found.Pnp481
import found.Pnp483

namespace Found.Pnp485

open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF)
open Found.Pnp339 (vs)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (Agr evC_congr)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp393 (extV cons_ext)
open Found.Pnp439 (BL)
open Found.Pnp449 (eqTR)
open Found.Pnp451 (InReg)
open Found.Pnp454 (eqTR_eq)
open Found.Pnp461 (kd pre)
open Found.Pnp465 (allT_mono allT_neg)
open Found.Pnp466 (GR layerR)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp478 (cntB sumL)
open Found.Pnp479 (pmOf pmOf_in chOf count_split)
open Found.Pnp480 (extL cnt_congr)
open Found.Pnp481 (toF)
open Found.Pnp482 (toF_extL)
open Found.Pnp483 (regT region_cnt fill_len)
open Found.Pnp484 (regT_congr)

theorem sum_congr {α : Type} (f g : α -> Nat) : forall X : List α, (forall x, x ∈ X -> f x = g x) -> sumL f X = sumL g X
  | [], _ => rfl
  | x :: X, h => by
    show f x + sumL f X = g x + sumL g X
    rw [h x (List.Mem.head _), sum_congr f g X (fun y hy => h y (List.Mem.tail _ hy))]

theorem pre_inS (S : Nat -> Prop) (t : Nat) (b : Bool) (f : LC) (h : AllT (InS S) f) : AllT (InS S) (pre t b f) := by
  unfold pre
  cases kd t b with
  | true => exact h
  | false => exact allT_neg _ (inS_negT S) f h

/-- A passed region test gives the region. -/
theorem inReg_of_regT (k : Nat) (Ds : List DNF) (x : Choice) (a : Nat -> Bool) (hc : Cons a (get x.1.1))
    (h : regT k Ds x a = true) : InReg k a Ds (get x.1.1) (x.1.2, x.2) := by
  have e := eqTR_eq _ _ h
  have r := (pmOf_in k a Ds (get x.1.1) hc).2
  have e2 : (x.1.2, x.2) = pmOf k a Ds (get x.1.1) := by
    obtain ⟨⟨xv, xp⟩, xm⟩ := x
    have e3 : xp = (pmOf k a Ds (get xv)).1 := congrArg (fun z => z.1.2) e
    have e4 : xm = (pmOf k a Ds (get xv)).2 := congrArg (fun z => z.2) e
    show (xp, xm) = pmOf k a Ds (get xv)
    rw [e3, e4]
  rw [e2]
  exact r

/-- The count of one region, on the renamed circuit. -/
theorem cnt_region (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 1) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 1) b f)) d u) :
    cntB (fun a => evC a f && eqTR x (chOf k (lvD (pre (t + 1) b f)) u a)) ((BL (l + d)).map toF) =
      cntB (fun c => evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) &&
        regT k (lvD (pre (t + 1) b f)) x (extV x.1.1 (toF c))) (BL (stars x.1.1)) := by
  obtain ⟨bs, hbs, ex, _⟩ := mem_grp k _ d u x hx
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  refine (region_cnt k _ l d u hu x hx (fun a => evC a f)).trans ?_
  refine cnt_congr _ _ _ (fun c _ => ?_)
  have hag : forall w, w < l + d -> toF (extL x.1.1 c) w = extV x.1.1 (toF c) w :=
    fun w hw => toF_extL x.1.1 c w (by rw [hvl]; exact hw)
  have hD : forall D, D ∈ lvD (pre (t + 1) b f) -> forall s, s ∈ D -> forall w, w ∈ vs s -> w < l + d :=
    pre_inS _ (t + 1) b f hS
  have er := regT_congr k (fun w => w < l + d) _ _ hag _ hD x
  have ev : evC (toF (extL x.1.1 c)) f = evC (extV x.1.1 (toF c)) f :=
    evC_congr _ _ f (allT_mono _ _ (fun s hs w hw => hag w (hs w hw)) f hS)
  show (evC (toF (extL x.1.1 c)) f && regT k (lvD (pre (t + 1) b f)) x (toF (extL x.1.1 c))) =
    (evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) && regT k (lvD (pre (t + 1) b f)) x (extV x.1.1 (toF c)))
  rw [er, ev]
  cases et : regT k (lvD (pre (t + 1) b f)) x (extV x.1.1 (toF c)) with
  | false =>
    cases evC (extV x.1.1 (toF c)) f <;> cases evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) <;> rfl
  | true =>
    have hr := inReg_of_regT k _ x (extV x.1.1 (toF c)) (cons_ext x.1.1 (toF c)) et
    have h3 := (layerR k t (l + d) b f x.1.1 hvl hl hS (toF c) (x.1.2, x.2) hr).2.2
    rw [h3]

/-- One level: the count of f is the sum of the region counts of the next level. -/
theorem level_count (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 1) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d) :
    cntB (fun a => evC a f) ((BL (l + d)).map toF) =
      sumL (fun x => cntB (fun c => evC (toF c) (GR k t b f x.1.1 (x.1.2, x.2)) &&
        regT k (lvD (pre (t + 1) b f)) x (extV x.1.1 (toF c))) (BL (stars x.1.1)))
        (grp k (lvD (pre (t + 1) b f)) d u) := by
  exact (count_split k (lvD (pre (t + 1) b f)) l d u hu (fun a => evC a f) ((BL (l + d)).map toF)).symm.trans
    (sum_congr (fun x => cntB (fun a => evC a f && eqTR x (chOf k (lvD (pre (t + 1) b f)) u a)) ((BL (l + d)).map toF))
      _ _ (fun x hx => cnt_region k t b f l d hl hS u hu x hx))

end Found.Pnp485

#print axioms Found.Pnp485.sum_congr
#print axioms Found.Pnp485.pre_inS
#print axioms Found.Pnp485.inReg_of_regT
#print axioms Found.Pnp485.cnt_region
#print axioms Found.Pnp485.level_count
