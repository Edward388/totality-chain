/-
  T330 piece 588. found/Pnp588 -- counting the leaves of the IMP-style tree over all restrictions
  (route W, algorithmic side: q7 of the IMP-style tree, the number of leaf regions, path length by
  path length).

  leafPairsQ lists, for each restriction v of V, the pairs (v, p) with p a root-to-leaf path of
  length s of the IMP-style tree seqQ at v. The list has no repetitions, every pair is bad
  (Pnp587.path_badQ), so by Pnp586.bad_countQ, for restrictions with k0 + s stars among n variables
  and s < (k+1)(R+1),
      #{(v, leaf path of length s)} <= ((m+1)^R (8 w)^s) (2^s cR n k0)        (leaf_countQ).
    * leafPairsQ, mem_leafPairsQ, leafPairsQ_dist, leaf_countQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp587
import found.Pnp567

namespace Found.Pnp588

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR vk_nodup mem_map_inv)
open Found.Pnp373 (filtB mem_filtB)
open Found.Pnp446 (fullP bindL mem_bindL fullP_follows)
open Found.Pnp448 (DistL nodupB_of_dist dist_map dist_filt dist_fullP dist_bindL)
open Found.Pnp563 (beq_eq')
open Found.Pnp564 (eqNB eqNB_eq)
open Found.Pnp567 (dist_of_nodupB)
open Found.Pnp572 (seqQ)
open Found.Pnp586 (bad_countQ)
open Found.Pnp587 (path_badQ)

/-- The pairs (restriction, leaf path of length s of its IMP-style tree). -/
def leafPairsQ (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (s : Nat)
    (V : List (List (Option Bool))) : List (List (Option Bool) × List (Nat × Bool)) :=
  bindL V (fun v => (filtB (fun p => Nat.beq p.length s) (fullP (seqQ h k fuel Ds (get v)))).map (fun p => (v, p)))

theorem mem_leafPairsQ (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (s : Nat)
    (V : List (List (Option Bool))) (x : List (Option Bool) × List (Nat × Bool)) (hx : x ∈ leafPairsQ h k fuel Ds s V) :
    x.1 ∈ V /\ x.2 ∈ fullP (seqQ h k fuel Ds (get x.1)) /\ x.2.length = s := by
  obtain ⟨v, hv, hxv⟩ := mem_bindL _ x V hx
  obtain ⟨p, hp, ep⟩ := mem_map_inv _ _ x hxv
  have hf := mem_filtB _ _ p hp
  rw [ep]
  exact ⟨hv, hf.1, beq_eq' _ _ hf.2⟩

theorem leafPairsQ_dist (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) (s : Nat)
    (V : List (List (Option Bool))) (hV : DistL V) : DistL (leafPairsQ h k fuel Ds s V) := by
  refine dist_bindL _ V hV (fun v _ => dist_map _ _ (fun _ _ _ _ e => congrArg Prod.snd e)
    (dist_filt _ _ (dist_fullP _))) ?_
  intro x y a b _ _ ha hb eab
  obtain ⟨p, _, ep⟩ := mem_map_inv _ _ a ha
  obtain ⟨q, _, eq'⟩ := mem_map_inv _ _ b hb
  have e1 : a.1 = x := by rw [ep]
  have e2 : b.1 = y := by rw [eq']
  rw [← e1, ← e2, eab]

/-- Leaf paths of length s of the IMP-style tree, over all restrictions with k0 + s stars. -/
theorem leaf_countQ (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (n k0 s w R : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hR : s < (k + 1) * (R + 1)) :
    (leafPairsQ h k fuel Ds s (VK n (k0 + s))).length <=
      ((Ds.length + 1) ^ R * (w * 4 * 2) ^ s) * (2 ^ s * cR n k0) := by
  have hd := leafPairsQ_dist h k fuel Ds s _
    (dist_of_nodupB (eqL eqOB) (eqL_refl eqOB eqOB_refl) _ (vk_nodup n (k0 + s)))
  refine bad_countQ Ds n k0 R s w hw _
    (nodupB_of_dist _ (eqP_eq (eqL eqOB) (eqL eqNB) (eqL_eq eqOB eqOB_eq) (eqL_eq eqNB eqNB_eq)) _ hd) ?_
  intro x hx
  have hm := mem_leafPairsQ h k fuel Ds s _ x hx
  obtain ⟨c, hf⟩ := fullP_follows _ x.2 hm.2.1
  have hR' : x.2.length < (k + 1) * (R + 1) := by rw [hm.2.2]; exact hR
  have hb := path_badQ Ds h hh k fuel hcs Ds (fun _ hD => hD) n R hn x.1 x.2 c hf hR'
  rw [hm.2.2] at hb
  exact ⟨hm.1, hb⟩

end Found.Pnp588

#print axioms Found.Pnp588.mem_leafPairsQ
#print axioms Found.Pnp588.leafPairsQ_dist
#print axioms Found.Pnp588.leaf_countQ
