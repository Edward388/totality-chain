/-
  T330 piece 470. found/Pnp470 -- the region count for any list of regions, and an averaging step
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3, fixing the star
  set instead of averaging over all restrictions).

  The count of Pnp454 regions_total holds for every list of (restriction, path, mask) triples
  without repetitions whose restrictions have l stars among l + d variables and whose regions are
  listed (regions_totalL): such a list has at most 2 cnt(m, t) cR(l + d, l) elements. If a list is
  the concatenation of groups g u over a nonempty list U, some group has at most the average size:
  |g u| |U| <= |concatenation| (avg). Together: grouping the restrictions by their star set, some
  star set carries at most 2 cnt(m, t) cR(l + d, l) / |U| regions.
    * regions_totalL, avg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp454
import found.Pnp464
import found.Pnp337
import found.Pnp339
import found.Pnp350
import found.Pnp365
import found.Pnp368
import found.Pnp369
import found.Pnp373
import found.Pnp442
import found.Pnp446
import found.Pnp449
import found.Pnp450
import found.Pnp453

namespace Found.Pnp470

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB)
open Found.Pnp369 (VK cR)
open Found.Pnp373 (filtB mem_filtB nodup_filtB)
open Found.Pnp442 (cnt)
open Found.Pnp446 (regs bindL)
open Found.Pnp449 (eqTR)
open Found.Pnp450 (region_ratio)
open Found.Pnp453 (ratio_half geom_total)
open Found.Pnp454 (len_le_split path_le assoc3)
open Found.Pnp464 (len_app)

/-- The total number of regions in any list of listed regions without repetitions. -/
theorem regions_totalL (Ds : List DNF) (k l d w t : Nat) (hlt : l < (k + 1) * (t + 1))
    (hA : 1 <= 16 * w * l) (h2 : 2 * (16 * w * l) <= d)
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hnd : NodupB eqTR L)
    (hmem : forall x, x ∈ L -> x.1.1 ∈ VK (l + d) l /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1)) :
    L.length <= 2 * (cnt Ds.length t * cR (l + d) l) := by
  have hle : forall x, x ∈ L -> x.1.2.length <= l := fun x hx => by
    have hm := hmem x hx
    exact path_le Ds k (l + d) l hcs hn x.1.1 hm.1 (x.1.2, x.2) hm.2
  rw [len_le_split (fun x => x.1.2.length) l _ hle]
  refine geom_total _ _ l (fun s hs => ?_)
  obtain ⟨k0, hk0⟩ := Nat.le.dest hs
  have e1 : l + d = k0 + s + d := by rw [← hk0, Nat.add_comm s k0]
  have e2 : l = k0 + s := by rw [← hk0, Nat.add_comm s k0]
  have hst : s < (k + 1) * (t + 1) := Nat.lt_of_le_of_lt hs hlt
  have hr := region_ratio Ds k0 s d w k t hst hcs (by rw [← e1]; exact hn) hw
    (filtB (fun x => Nat.beq x.1.2.length s) L)
    (nodup_filtB _ _ _ hnd) (fun x hx => by
      have hm := mem_filtB _ _ x hx
      have hm2 := hmem x hm.1
      refine ⟨?_, hm2.2, Found.Pnp329.beq_eq _ _ hm.2⟩
      have h0 := hm2.1
      rw [e1, e2] at h0
      exact h0)
  rw [← e2] at hr
  have hr2 : (filtB (fun x => Nat.beq x.1.2.length s) L).length * d ^ s <=
      (cnt Ds.length t * cR (l + d) l) * (16 * w * l) ^ s := by
    rw [← assoc3]; exact hr
  exact ratio_half _ _ _ d s hA h2 hr2


/-- Some group has at most the average size. -/
theorem avg {α β : Type} (g : α -> List β) : forall U : List α, Not (U = []) ->
    Exists fun u => u ∈ U /\ (g u).length * U.length <= (bindL U g).length
  | [], h => False.elim (h rfl)
  | [u], _ => by
    refine ⟨u, List.Mem.head _, ?_⟩
    show (g u).length * 1 <= (g u ++ bindL [] g).length
    rw [len_app, Nat.mul_one]
    exact Nat.le_add_right _ _
  | u :: u' :: U, _ => by
    obtain ⟨x, hx, hb⟩ := avg g (u' :: U) (fun h0 => nomatch h0)
    have et : (bindL (u :: u' :: U) g).length = (g u).length + (bindL (u' :: U) g).length := len_app _ _
    have el : (u :: u' :: U).length = (u' :: U).length + 1 := rfl
    cases Nat.lt_or_ge (g u).length (g x).length with
    | inl hlt =>
      refine ⟨u, List.Mem.head _, ?_⟩
      rw [et, el, Nat.left_distrib, Nat.mul_one, Nat.add_comm _ (g u).length]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)) hb) _
    | inr hge =>
      refine ⟨x, List.Mem.tail _ hx, ?_⟩
      rw [et, el, Nat.left_distrib, Nat.mul_one, Nat.add_comm _ (g x).length]
      exact Nat.add_le_add hge hb

end Found.Pnp470

#print axioms Found.Pnp470.regions_totalL
#print axioms Found.Pnp470.avg
