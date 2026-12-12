/-
  T330 piece 483. found/Pnp483 -- the count of one region is a count on its stars (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3, each region is a subcube
  with a region test, counted on its free variables).

  For a choice x = ((v, p), m) in grp k Ds d u of the star set u in UM l d, a bit list as of
  length l + d has the choice x (chOf of Pnp479) exactly when as agrees with the fixed places of v
  and the computed region of toF as under v is (p, m) (chOf_test). Hence, for every predicate P,
      #{as in BL (l + d) : P (toF as) and x = chOf (toF as)}
        = #{cs in BL (stars v) : P (toF (extL v cs)) and the region of toF (extL v cs) is (p, m)}
  (region_cnt). With count_split of Pnp479, the count of P is the sum of these over the regions.
    * regT;
    * bool_ext, fill_len, chOf_test, region_cnt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp479
import found.Pnp481
import found.Pnp337
import found.Pnp365
import found.Pnp366
import found.Pnp369
import found.Pnp439
import found.Pnp449
import found.Pnp454
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp476
import found.Pnp478
import found.Pnp480

namespace Found.Pnp483

open Found.Pnp337 (DNF)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (vk_sound)
open Found.Pnp439 (BL)
open Found.Pnp449 (eqTR)
open Found.Pnp454 (eqTR_eq)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM fill um_nf fill_vk)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp476 (bsOf bsOf_unique cons_bsOf)
open Found.Pnp478 (cntB)
open Found.Pnp479 (pmOf chOf eqTR_refl)
open Found.Pnp480 (consB extL cnt_map cnt_congr cnt_ext)
open Found.Pnp481 (toF cons_of_consB consB_of_cons)

/-- The region test of x for the assignment a. -/
def regT (k : Nat) (Ds : List DNF) (x : Choice) (a : Nat -> Bool) : Bool :=
  eqTR x ((x.1.1, (pmOf k a Ds (get x.1.1)).1), (pmOf k a Ds (get x.1.1)).2)

theorem bool_ext : forall (p q : Bool), (p = true -> q = true) -> (q = true -> p = true) -> p = q
  | true, true, _, _ => rfl
  | false, false, _, _ => rfl
  | true, false, h, _ => (h rfl).symm
  | false, true, _, h => h rfl

theorem fill_len (l d : Nat) (u bs : List Bool) (hu : u ∈ UM l d) (hb : bs.length = d) :
    (fill u bs).length = l + d :=
  (vk_sound (l + d) l (fill u bs) (fill_vk l d u bs hu hb)).1

/-- The choice test as a consistency check and a region test. -/
theorem chOf_test (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k Ds d u) (as : List Bool) (ha : as.length = l + d) :
    eqTR x (chOf k Ds u (toF as)) = (consB x.1.1 as && regT k Ds x (toF as)) := by
  obtain ⟨bs, hbs, ex, _⟩ := mem_grp k Ds d u x hx
  have hn : Found.Pnp471.nf u = d := um_nf l d u hu
  have hbl : bs.length = Found.Pnp471.nf u := by rw [hn]; exact bl_len d bs hbs
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  cases ec : consB x.1.1 as with
  | true =>
    have hc := cons_of_consB x.1.1 as ec
    rw [ex] at hc
    have eb : bs = bsOf u 0 (toF as) := bsOf_unique (toF as) u bs hbl hc
    have ev : fill u (bsOf u 0 (toF as)) = x.1.1 := by rw [ex, eb]
    show eqTR x ((fill u (bsOf u 0 (toF as)), (pmOf k (toF as) Ds (get (fill u (bsOf u 0 (toF as))))).1),
        (pmOf k (toF as) Ds (get (fill u (bsOf u 0 (toF as))))).2) = (true && regT k Ds x (toF as))
    rw [ev]
    rfl
  | false =>
    cases et : eqTR x (chOf k Ds u (toF as)) with
    | false => rfl
    | true =>
      have e := eqTR_eq _ _ et
      have hc : Found.Pnp329.Cons (toF as) (get x.1.1) := by
        rw [e]
        exact cons_bsOf (toF as) u
      have r := consB_of_cons x.1.1 as (ha.trans hvl.symm) hc
      rw [ec] at r
      exact nomatch r

/-- The count of one region. -/
theorem region_cnt (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k Ds d u) (P : (Nat -> Bool) -> Bool) :
    cntB (fun a => P a && eqTR x (chOf k Ds u a)) ((BL (l + d)).map toF) =
      cntB (fun cs => P (toF (extL x.1.1 cs)) && regT k Ds x (toF (extL x.1.1 cs))) (BL (stars x.1.1)) := by
  obtain ⟨bs, hbs, ex, _⟩ := mem_grp k Ds d u x hx
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have e1 : cntB (fun as => P (toF as) && eqTR x (chOf k Ds u (toF as))) (BL (l + d)) =
      cntB (fun as => consB x.1.1 as && (P (toF as) && regT k Ds x (toF as))) (BL (l + d)) := by
    refine cnt_congr _ _ _ (fun as has => ?_)
    show (P (toF as) && eqTR x (chOf k Ds u (toF as))) = (consB x.1.1 as && (P (toF as) && regT k Ds x (toF as)))
    rw [chOf_test k Ds l d u hu x hx as (bl_len (l + d) as has)]
    cases P (toF as) <;> cases consB x.1.1 as <;> cases regT k Ds x (toF as) <;> rfl
  have e2 := cnt_ext x.1.1 (fun as => P (toF as) && regT k Ds x (toF as))
  rw [hvl] at e2
  exact (cnt_map _ toF _).trans (e1.trans e2)

end Found.Pnp483

#print axioms Found.Pnp483.bool_ext
#print axioms Found.Pnp483.fill_len
#print axioms Found.Pnp483.chOf_test
#print axioms Found.Pnp483.region_cnt
