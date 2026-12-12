/-
  T330 piece 595. found/Pnp595 -- the leaf counts of the IMP-style tree over any list of distinct
  restrictions with l stars (route W, algorithmic side: Pnp588, Pnp589 and Pnp594 with the list of
  all restrictions VK (l+d) l replaced by any sublist V without repetitions, so that the
  restrictions of one star set can be counted on their own).

  If V has no repetitions and every element of V is in VK n (k0 + s), the pairs (v, leaf path of
  length s) over V are at most ((m+1)^R (8 w)^s) (2^s cR n k0) (leaf_countQV). With the parameters of
  Pnp589 the same steps give leaf_sQV, leaf_avgQV and, through Pnp594.tot_eq and Pnp594.path_len,
      totL V <= 2 cR (l+d) l                                              (total_leavesV)
  for every such V with V inside VK (l+d) l.
    * leaf_countQV, leaf_sQV, leaf_avgQV, total_leavesV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp594

namespace Found.Pnp595

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (eqL eqL_eq eqP_eq)
open Found.Pnp369 (eqOB eqOB_eq VK cR)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp446 (fullP fullP_follows)
open Found.Pnp448 (DistL nodupB_of_dist)
open Found.Pnp564 (eqNB eqNB_eq)
open Found.Pnp569 (sumTo halve)
open Found.Pnp570 (geo_sumB)
open Found.Pnp572 (seqQ)
open Found.Pnp586 (bad_countQ)
open Found.Pnp587 (path_badQ)
open Found.Pnp588 (leafPairsQ mem_leafPairsQ leafPairsQ_dist)
open Found.Pnp589 (exR bound_M pow_mono r1 r2)
open Found.Pnp594 (totL tot_eq path_len r3)

/-- Leaf paths of length s over any distinct restrictions with k0 + s stars. -/
theorem leaf_countQV (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (n k0 s w R : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hR : s < (k + 1) * (R + 1))
    (V : List (List (Option Bool))) (hV : DistL V) (hsub : forall v, v ∈ V -> v ∈ VK n (k0 + s)) :
    (leafPairsQ h k fuel Ds s V).length <=
      ((Ds.length + 1) ^ R * (w * 4 * 2) ^ s) * (2 ^ s * cR n k0) := by
  have hd := leafPairsQ_dist h k fuel Ds s V hV
  refine bad_countQ Ds n k0 R s w hw _
    (nodupB_of_dist _ (eqP_eq (eqL eqOB) (eqL eqNB) (eqL_eq eqOB eqOB_eq) (eqL_eq eqNB eqNB_eq)) _ hd) ?_
  intro x hx
  have hm := mem_leafPairsQ h k fuel Ds s V x hx
  obtain ⟨c, hf⟩ := fullP_follows _ x.2 hm.2.1
  have hR' : x.2.length < (k + 1) * (R + 1) := by rw [hm.2.2]; exact hR
  have hb := path_badQ Ds h hh k fuel hcs Ds (fun _ hD => hD) n R hn x.1 x.2 c hf hR'
  rw [hm.2.2] at hb
  exact ⟨hsub x.1 hm.1, hb⟩

theorem leaf_sQV (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (k0 s d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k0 + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * (k0 + s)))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * (k0 + s))) <= d)
    (V : List (List (Option Bool))) (hV : DistL V) (hsub : forall v, v ∈ V -> v ∈ VK (k0 + s + d) (k0 + s)) :
    (leafPairsQ h k fuel Ds s V).length * 2 ^ s <= cR (k0 + s + d) (k0 + s) := by
  obtain ⟨R, hR1, hR2⟩ := exR k s
  have hb := leaf_countQV h hh k fuel Ds (k0 + s + d) k0 s w R hcs hn hw hR2 V hV hsub
  have hr := cr_ratio (k0 + s + d) d s k0 (Nat.le_refl _)
  have hM : (Ds.length + 1) ^ R <= q ^ s :=
    Nat.le_trans (bound_M Ds.length q k hq R) (pow_mono q hq1 _ _ hR1)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  rw [r1] at h1
  have h2 := Nat.mul_le_mul_left ((Ds.length + 1) ^ R * (w * 4 * 2) ^ s * 2 ^ s) hr
  have h3 := Nat.mul_le_mul_right ((2 * (k0 + s)) ^ s * cR (k0 + s + d) (k0 + s))
    (Nat.mul_le_mul_right (2 ^ s) (Nat.mul_le_mul_right ((w * 4 * 2) ^ s) hM))
  rw [r2 (q ^ s) ((w * 4 * 2) ^ s) (2 ^ s) ((2 * (k0 + s)) ^ s) (cR (k0 + s + d) (k0 + s))] at h3
  rw [← mul_pow', ← mul_pow', ← mul_pow'] at h3
  have h4 := Nat.le_trans h1 (Nat.le_trans h2 h3)
  refine halve _ _ (q * (w * 4 * 2) * 2 * (2 * (k0 + s))) s hc ?_
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Found.Pnp101.pow_le hd s)) h4

/-- All leaves up to depth S over V: at most 2 cR (l+d) l. -/
theorem leaf_avgQV (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (l d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * l))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * l)) <= d)
    (V : List (List (Option Bool))) (hV : DistL V) (hsub : forall v, v ∈ V -> v ∈ VK (l + d) l)
    (S : Nat) (hS : S <= l) :
    sumTo (fun s => (leafPairsQ h k fuel Ds s V).length) S * 2 ^ S + cR (l + d) l <=
      cR (l + d) l * 2 ^ (S + 1) := by
  refine geo_sumB _ _ S (fun s hs => ?_)
  obtain ⟨k0, hk⟩ := Nat.le.dest (Nat.le_trans hs hS)
  have e : k0 + s = l := (Nat.add_comm k0 s).trans hk
  subst e
  exact leaf_sQV h hh k fuel Ds k0 s d w q hcs hn hw hq1 hq hc hd V hV hsub

/-- All leaves of the IMP-style trees over V: at most 2 cR (l+d) l. -/
theorem total_leavesV (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (l d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * l))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * l)) <= d)
    (V : List (List (Option Bool))) (hV : DistL V) (hsub : forall v, v ∈ V -> v ∈ VK (l + d) l) :
    totL h k fuel Ds V <= 2 * cR (l + d) l := by
  have ha := leaf_avgQV h hh k fuel Ds l d w q hcs hn hw hq1 hq hc hd V hV hsub l (Nat.le_refl l)
  rw [tot_eq h k fuel Ds l V
    (fun v hv p hp => path_len h hh k fuel Ds (l + d) l hcs hn v (hsub v hv) p hp)] at ha
  have h1 := Nat.le_trans (Nat.le_add_right _ _) ha
  have e : cR (l + d) l * 2 ^ (l + 1) = (2 * cR (l + d) l) * 2 ^ l := r3 (cR (l + d) l) (2 ^ l)
  rw [e] at h1
  exact Found.Pnp101.cancel_r (pow_mono 2 (Nat.succ_le_succ (Nat.zero_le 1)) 0 l (Nat.zero_le l)) h1

end Found.Pnp595

#print axioms Found.Pnp595.leaf_countQV
#print axioms Found.Pnp595.leaf_sQV
#print axioms Found.Pnp595.leaf_avgQV
#print axioms Found.Pnp595.total_leavesV
