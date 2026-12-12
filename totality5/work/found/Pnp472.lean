/-
  T330 piece 472. found/Pnp472 -- a good star set (route W, algorithmic side: Impagliazzo,
  Matthews and Paturi 2012, Lemma 3.3 with a fixed star set U, by averaging instead of a random
  choice).

  grp k Ds d u lists the regions of all restrictions with star set u (Pnp471 fill u bs over all d
  bits bs); tot lists the groups of all star sets of UM l d. Every element of tot is a listed
  region of a vector of VK (l + d) l (tot_mem), and tot has no repetitions (grp_dist, tot_dist,
  through pat_fill and unf_fill). So by Pnp470 regions_totalL and avg some star set u has
      |grp u| * |UM l d| <= 2 cnt(m, t) cR(l + d, l)                      (good_mask),
  that is, the regions of the restrictions with star set u, over all 2^d values of the fixed
  places, number at most 2 cnt(m, t) 2^d (since cR(l + d, l) = |UM l d| 2^d).
    * grp, tot;
    * bl_len, bl_dist, um_mem0, um_mem, mem_grp, tot_mem, grp_dist, tot_dist, good_mask.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp471
import found.Pnp470
import found.Pnp439
import found.Pnp337
import found.Pnp339
import found.Pnp350
import found.Pnp362
import found.Pnp365
import found.Pnp369
import found.Pnp385
import found.Pnp442
import found.Pnp446
import found.Pnp448
import found.Pnp454

namespace Found.Pnp472

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR mem_map_inv)
open Found.Pnp362 (mem_app_l mem_app_inv)
open Found.Pnp385 (mem_map')
open Found.Pnp439 (BL)
open Found.Pnp442 (cnt)
open Found.Pnp446 (regs bindL mem_bindL)
open Found.Pnp448 (DistL dist_map dist_app dist_bindL nodupB_of_dist regs_dist)
open Found.Pnp454 (eqTR_eq)
open Found.Pnp470 (regions_totalL avg)
open Found.Pnp471 (UM fill pat unf nf pat_fill unf_fill um_nf um_dist fill_vk cons_inj)

abbrev Choice := (List (Option Bool) × List (Nat × Bool)) × List Bool

/-- The regions of all restrictions with star set u. -/
def grp (k : Nat) (Ds : List DNF) (d : Nat) (u : List Bool) : List Choice :=
  bindL (BL d) (fun bs => (regs k Ds (get (fill u bs))).map (fun pm => ((fill u bs, pm.1), pm.2)))

/-- The groups of all star sets. -/
def tot (k : Nat) (Ds : List DNF) (l d : Nat) : List Choice := bindL (UM l d) (grp k Ds d)

theorem bl_len : forall (d : Nat) (bs : List Bool), bs ∈ BL d -> bs.length = d
  | 0, bs, h => by
    cases h with
    | head => rfl
    | tail _ h' => cases h'
  | d + 1, bs, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ bs h1
      rw [e]; exact congrArg Nat.succ (bl_len d x hx)
    | inr h2 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ bs h2
      rw [e]; exact congrArg Nat.succ (bl_len d x hx)

theorem bl_dist : forall d : Nat, DistL (BL d)
  | 0 => And.intro (fun _ h _ => nomatch h) True.intro
  | d + 1 =>
    dist_app _ _ (dist_map _ _ (fun x y _ _ e => cons_inj false x y e) (bl_dist d))
      (dist_map _ _ (fun x y _ _ e => cons_inj true x y e) (bl_dist d))
      (fun a b ha hb e => by
        obtain ⟨x, _, ex⟩ := mem_map_inv _ _ a ha
        obtain ⟨y, _, ey⟩ := mem_map_inv _ _ b hb
        rw [ex, ey] at e
        cases e)

/-- Every UM l d has a member. -/
theorem um_mem0 : forall d : Nat, Exists fun u => u ∈ UM 0 d
  | 0 => ⟨[], List.Mem.head _⟩
  | d + 1 => by
    obtain ⟨u, hu⟩ := um_mem0 d
    exact ⟨false :: u, mem_map' _ _ _ hu⟩

theorem um_mem : forall l d : Nat, Exists fun u => u ∈ UM l d
  | 0, d => um_mem0 d
  | l + 1, 0 => by
    obtain ⟨u, hu⟩ := um_mem l 0
    exact ⟨true :: u, mem_map' _ _ _ hu⟩
  | l + 1, d + 1 => by
    obtain ⟨u, hu⟩ := um_mem l (d + 1)
    exact ⟨true :: u, mem_app_l _ _ (mem_map' _ _ _ hu)⟩

theorem mem_grp (k : Nat) (Ds : List DNF) (d : Nat) (u : List Bool) (x : Choice) (h : x ∈ grp k Ds d u) :
    Exists fun bs => bs ∈ BL d /\ x.1.1 = fill u bs /\ (x.1.2, x.2) ∈ regs k Ds (get (fill u bs)) := by
  obtain ⟨bs, hbs, hx⟩ := mem_bindL _ x _ h
  obtain ⟨pm, hpm, e⟩ := mem_map_inv _ _ x hx
  rw [e]
  exact ⟨bs, hbs, rfl, hpm⟩

theorem tot_mem (k : Nat) (Ds : List DNF) (l d : Nat) (x : Choice) (h : x ∈ tot k Ds l d) :
    x.1.1 ∈ VK (l + d) l /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1) := by
  obtain ⟨u, hu, hx⟩ := mem_bindL _ x _ h
  obtain ⟨bs, hbs, e, hr⟩ := mem_grp k Ds d u x hx
  rw [e]
  exact ⟨fill_vk l d u bs hu (bl_len d bs hbs), hr⟩

theorem trip_inj (v : List (Option Bool)) (x y : List (Nat × Bool) × List Bool)
    (h : ((v, x.1), x.2) = ((v, y.1), y.2)) : x = y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have e1 : x1 = y1 := congrArg (fun z => z.1.2) h
  have e2 : x2 = y2 := congrArg (fun z => z.2) h
  rw [e1, e2]

theorem grp_dist (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) :
    DistL (grp k Ds d u) := by
  refine dist_bindL _ (BL d) (bl_dist d)
    (fun bs _ => dist_map _ _ (fun x y _ _ e => trip_inj _ x y e) (regs_dist k Ds _)) ?_
  intro bs bs' a b hbs hbs' ha hb e
  obtain ⟨p, _, ea⟩ := mem_map_inv _ _ a ha
  obtain ⟨q, _, eb⟩ := mem_map_inv _ _ b hb
  have ef : fill u bs = fill u bs' := by
    have e2 := congrArg (fun z : Choice => z.1.1) e
    rw [ea, eb] at e2
    exact e2
  have hn : nf u = d := um_nf l d u hu
  have r1 := unf_fill u bs (by rw [hn]; exact bl_len d bs hbs)
  have r2 := unf_fill u bs' (by rw [hn]; exact bl_len d bs' hbs')
  rw [← r1, ← r2, ef]

theorem tot_dist (k : Nat) (Ds : List DNF) (l d : Nat) : DistL (tot k Ds l d) := by
  refine dist_bindL _ (UM l d) (um_dist l d) (fun u hu => grp_dist k Ds l d u hu) ?_
  intro u u' a b _ _ ha hb e
  obtain ⟨bs, _, ea, _⟩ := mem_grp k Ds d u a ha
  obtain ⟨bs', _, eb, _⟩ := mem_grp k Ds d u' b hb
  have e2 : fill u bs = fill u' bs' := by
    rw [← ea, ← eb, e]
  rw [← pat_fill u bs, ← pat_fill u' bs', e2]

/-- Some star set carries at most the average number of regions. -/
theorem good_mask (Ds : List DNF) (k l d w t : Nat) (hlt : l < (k + 1) * (t + 1))
    (hA : 1 <= 16 * w * l) (h2 : 2 * (16 * w * l) <= d)
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w) :
    Exists fun u => u ∈ UM l d /\
      (grp k Ds d u).length * (UM l d).length <= 2 * (cnt Ds.length t * cR (l + d) l) := by
  have hne : Not (UM l d = []) := fun h0 => by
    obtain ⟨u, hu⟩ := um_mem l d
    rw [h0] at hu
    cases hu
  obtain ⟨u, hu, hav⟩ := avg (grp k Ds d) (UM l d) hne
  have hT := regions_totalL Ds k l d w t hlt hA h2 hcs hn hw (tot k Ds l d)
    (nodupB_of_dist _ eqTR_eq _ (tot_dist k Ds l d)) (fun x hx => tot_mem k Ds l d x hx)
  exact ⟨u, hu, Nat.le_trans hav hT⟩

end Found.Pnp472

#print axioms Found.Pnp472.bl_len
#print axioms Found.Pnp472.bl_dist
#print axioms Found.Pnp472.um_mem0
#print axioms Found.Pnp472.um_mem
#print axioms Found.Pnp472.mem_grp
#print axioms Found.Pnp472.tot_mem
#print axioms Found.Pnp472.trip_inj
#print axioms Found.Pnp472.grp_dist
#print axioms Found.Pnp472.tot_dist
#print axioms Found.Pnp472.good_mask
