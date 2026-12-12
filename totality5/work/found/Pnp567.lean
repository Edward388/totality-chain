/-
  T330 piece 567. found/Pnp567 -- counting the leaves of the adaptive tree over all restrictions
  (route W, algorithmic side: the number of leaf regions of the adaptive tree, path length by path
  length).

  leafPairs lists, for each restriction v of V, the pairs (v, p) with p a root-to-leaf path of
  length s of the adaptive tree seqK at v (Pnp446.fullP). The list has no repetitions (dist_of_nodupB,
  Pnp448.dist_fullP, dist_bindL), every pair is bad (Pnp566.path_badP), so by Pnp565.bad_count_allP,
  for restrictions with k0 + s stars among n variables,
      #{(v, leaf path of length s)} <= 2^m * cR n k0 * (8 w)^s           (leaf_count).
    * leafPairs; dist_of_nodupB, mem_leafPairs, leafPairs_dist, leaf_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp566
import found.Pnp448

namespace Found.Pnp567

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR vk_nodup mem_map_inv)
open Found.Pnp373 (filtB mem_filtB)
open Found.Pnp446 (fullP bindL mem_bindL fullP_follows)
open Found.Pnp448 (DistL nodupB_of_dist dist_map dist_filt dist_fullP dist_bindL)
open Found.Pnp551 (seqK)
open Found.Pnp563 (beq_eq')
open Found.Pnp564 (eqNB eqNB_eq)
open Found.Pnp565 (bad_count_allP)
open Found.Pnp566 (path_badP)

/-- The pairs (restriction, leaf path of length s of its adaptive tree). -/
def leafPairs (h : (Nat -> Option Bool) -> DT) (k : Nat) (Ds : List DNF) (s : Nat) (V : List (List (Option Bool))) :
    List (List (Option Bool) × List (Nat × Bool)) :=
  bindL V (fun v => (filtB (fun p => Nat.beq p.length s) (fullP (seqK h k Ds (get v)))).map (fun p => (v, p)))

theorem dist_of_nodupB {α : Type} (e : α -> α -> Bool) (hr : forall a, e a a = true) :
    forall L : List α, NodupB e L -> DistL L
  | [], _ => True.intro
  | a :: L, h => by
    have h' : (forall b, b ∈ L -> e b a = false) /\ NodupB e L := h
    refine And.intro (fun b hb eb => ?_) (dist_of_nodupB e hr L h'.2)
    have h1 := h'.1 b hb
    rw [eb, hr a] at h1
    cases h1

theorem mem_leafPairs (h : (Nat -> Option Bool) -> DT) (k : Nat) (Ds : List DNF) (s : Nat)
    (V : List (List (Option Bool))) (x : List (Option Bool) × List (Nat × Bool)) (hx : x ∈ leafPairs h k Ds s V) :
    x.1 ∈ V /\ x.2 ∈ fullP (seqK h k Ds (get x.1)) /\ x.2.length = s := by
  obtain ⟨v, hv, hxv⟩ := mem_bindL _ x V hx
  obtain ⟨p, hp, ep⟩ := mem_map_inv _ _ x hxv
  have hf := mem_filtB _ _ p hp
  rw [ep]
  exact ⟨hv, hf.1, beq_eq' _ _ hf.2⟩

theorem leafPairs_dist (h : (Nat -> Option Bool) -> DT) (k : Nat) (Ds : List DNF) (s : Nat)
    (V : List (List (Option Bool))) (hV : DistL V) : DistL (leafPairs h k Ds s V) := by
  refine dist_bindL _ V hV (fun v _ => dist_map _ _ (fun _ _ _ _ e => congrArg Prod.snd e)
    (dist_filt _ _ (dist_fullP _))) ?_
  intro x y a b _ _ ha hb eab
  obtain ⟨p, _, ep⟩ := mem_map_inv _ _ a ha
  obtain ⟨q, _, eq'⟩ := mem_map_inv _ _ b hb
  have e1 : a.1 = x := by rw [ep]
  have e2 : b.1 = y := by rw [eq']
  rw [← e1, ← e2, eab]

/-- Leaf paths of length s of the adaptive tree, over all restrictions with k0 + s stars. -/
theorem leaf_count (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k : Nat) (Ds : List DNF) (n k0 s w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (leafPairs h k Ds s (VK n (k0 + s))).length <= 2 ^ Ds.length * (cR n k0 * (w * 4 * 2) ^ s) := by
  have hd := leafPairs_dist h k Ds s _ (dist_of_nodupB (eqL eqOB) (eqL_refl eqOB eqOB_refl) _ (vk_nodup n (k0 + s)))
  refine bad_count_allP Ds n k0 s w hw _
    (nodupB_of_dist _ (eqP_eq (eqL eqOB) (eqL eqNB) (eqL_eq eqOB eqOB_eq) (eqL_eq eqNB eqNB_eq)) _ hd) ?_
  intro x hx
  have hm := mem_leafPairs h k Ds s _ x hx
  obtain ⟨c, hf⟩ := fullP_follows _ x.2 hm.2.1
  have hb := path_badP h hh k Ds n hcs hn x.1 x.2 (.leaf c) hf
  rw [hm.2.2] at hb
  exact ⟨hm.1, hb⟩

end Found.Pnp567

#print axioms Found.Pnp567.dist_of_nodupB
#print axioms Found.Pnp567.mem_leafPairs
#print axioms Found.Pnp567.leafPairs_dist
#print axioms Found.Pnp567.leaf_count
