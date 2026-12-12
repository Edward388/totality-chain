/-
  T330 piece 454. found/Pnp454 -- the total number of regions of the switching algorithm over all
  restrictions with l stars (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Lemma 3.3, as a count instead of an expectation).

  allTR lists the triples (restriction, path, mask) of all regions of all restrictions with l stars
  among n = l + d variables; it has no repetitions (allTR_nodup). Every region path has at most l
  steps (its variables are distinct stars of the restriction; path_le). Splitting by path length
  (len_le_split) and bounding each part by Pnp450.region_ratio and Pnp453.ratio_half, then summing
  (Pnp453.geom_total): when l < (k+1)(t+1), 1 <= 16 w l and 2 * 16 w l <= d,
      #regions <= 2 * cnt m t * cR n l                                (regions_total),
  that is, on average at most 2 cnt(m, t) <= 2 (m+1)^t regions per restriction.
    * bv, len_filt_cons, zero_sum, sumTo_congr, assoc3, beq_ne, sumTo_bump0, sumTo_bump, len_le_split;
    * dist_of_nodupB, eqTR_eq, allTR, mem_allTR, allTR_nodup, path_le, regions_total.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp453
import lib.Semi

namespace Found.Pnp454

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp364 (fsts fsts_len)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (DistV)
open Found.Pnp367 (nf_dist)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound vk_nodup mem_map_inv)
open Found.Pnp373 (filtB mem_filtB nodup_filtB eqBB eqBB_eq)
open Found.Pnp428 (pisS allBS)
open Found.Pnp433 (codeS_stars)
open Found.Pnp437 (seqT_good)
open Found.Pnp439 (sel)
open Found.Pnp442 (cnt)
open Found.Pnp446 (bindL regs mem_bindL reg_follows)
open Found.Pnp447 (reg_chain)
open Found.Pnp448 (DistL nodupB_of_dist dist_map dist_bindL regs_dist)
open Found.Pnp449 (eqTR)
open Found.Pnp450 (region_ratio)
open Found.Pnp453 (sumTo ratio_half geom_total)

def bv : Bool -> Nat
  | true => 1
  | false => 0

theorem len_filt_cons {α : Type} (g : α -> Bool) (x : α) (L : List α) :
    (filtB g (x :: L)).length = (filtB g L).length + bv (g x) := by
  show (match g x with
    | true => x :: filtB g L
    | false => filtB g L).length = _
  cases g x with
  | true => rfl
  | false => rfl

theorem zero_sum : forall l : Nat, sumTo (fun _ => 0) l = 0
  | 0 => rfl
  | l + 1 => by
    show sumTo (fun _ => 0) l + 0 = 0
    rw [zero_sum l]

theorem sumTo_congr (A B : Nat -> Nat) (e : forall s, A s = B s) : forall l : Nat, sumTo A l = sumTo B l
  | 0 => e 0
  | l + 1 => by
    show sumTo A l + A (l + 1) = sumTo B l + B (l + 1)
    rw [sumTo_congr A B e l, e (l + 1)]

theorem assoc3 (a b c : Nat) : a * (b * c) = (a * b) * c := by lib_nat

theorem beq_ne (j s : Nat) (h : s < j) : Nat.beq j s = false := by
  cases e : Nat.beq j s with
  | false => rfl
  | true => rw [Found.Pnp329.beq_eq j s e] at h; exact absurd h (Nat.lt_irrefl s)

theorem beq_ne' (j s : Nat) (h : j < s) : Nat.beq j s = false := by
  cases e : Nat.beq j s with
  | false => rfl
  | true => rw [Found.Pnp329.beq_eq j s e] at h; exact absurd h (Nat.lt_irrefl s)

theorem sumTo_bump0 (A : Nat -> Nat) (j : Nat) : forall l : Nat, l < j ->
    sumTo (fun s => A s + bv (Nat.beq j s)) l = sumTo A l
  | 0, h => by
    show A 0 + bv (Nat.beq j 0) = A 0
    rw [beq_ne j 0 h]
    try rfl
  | l + 1, h => by
    show sumTo (fun s => A s + bv (Nat.beq j s)) l + (A (l + 1) + bv (Nat.beq j (l + 1))) = sumTo A l + A (l + 1)
    rw [sumTo_bump0 A j l (Nat.lt_of_succ_lt h), beq_ne j (l + 1) h]
    try rfl

theorem sumTo_bump (A : Nat -> Nat) (j : Nat) : forall l : Nat, j <= l ->
    sumTo (fun s => A s + bv (Nat.beq j s)) l = sumTo A l + 1
  | 0, h => by
    have hj : j = 0 := Nat.le_antisymm h (Nat.zero_le j)
    rw [hj]
    try rfl
  | l + 1, h => by
    show sumTo (fun s => A s + bv (Nat.beq j s)) l + (A (l + 1) + bv (Nat.beq j (l + 1))) =
      sumTo A l + A (l + 1) + 1
    cases Nat.lt_or_ge l j with
    | inl hlt =>
      have hj : j = l + 1 := Nat.le_antisymm h hlt
      rw [sumTo_bump0 A j l hlt, hj, Found.Pnp115.beq_self (l + 1)]
      try rfl
    | inr hge =>
      rw [sumTo_bump A j l hge, beq_ne' j (l + 1) (Nat.lt_succ_of_le hge)]
      show sumTo A l + 1 + (A (l + 1) + 0) = sumTo A l + A (l + 1) + 1
      rw [Nat.add_zero, Nat.add_right_comm]
      try rfl

/-- A list whose entries have f-values at most l splits by the value. -/
theorem len_le_split {α : Type} (f : α -> Nat) (l : Nat) : forall L : List α, (forall x, x ∈ L -> f x <= l) ->
    L.length = sumTo (fun s => (filtB (fun x => Nat.beq (f x) s) L).length) l
  | [], _ => by
    have e : sumTo (fun s => (filtB (fun x => Nat.beq (f x) s) ([] : List α)).length) l = sumTo (fun _ => 0) l := rfl
    rw [e]
    exact (zero_sum l).symm
  | x :: L, h => by
    have ih := len_le_split f l L (fun y hy => h y (List.Mem.tail x hy))
    have e : sumTo (fun s => (filtB (fun y => Nat.beq (f y) s) (x :: L)).length) l =
        sumTo (fun s => (filtB (fun y => Nat.beq (f y) s) L).length + bv (Nat.beq (f x) s)) l :=
      sumTo_congr _ _ (fun s => len_filt_cons _ x L) l
    rw [e, sumTo_bump _ (f x) l (h x (List.Mem.head L)), ← ih]
    try rfl

theorem dist_of_nodupB {α : Type} (e : α -> α -> Bool) (he : forall a, e a a = true) :
    forall L : List α, NodupB e L -> DistL L
  | [], _ => True.intro
  | a :: L, h => by
    have h' : (forall b, b ∈ L -> e b a = false) /\ NodupB e L := h
    refine And.intro (fun b hb eb => ?_) (dist_of_nodupB e he L h'.2)
    have h1 := h'.1 b hb
    rw [eb, he a] at h1
    cases h1

theorem eqTR_eq : forall a b, eqTR a b = true -> a = b :=
  eqP_eq _ _ (eqP_eq _ _ (eqL_eq eqOB eqOB_eq) (eqL_eq _ (eqP_eq _ _ (fun a b h => Found.Pnp115.beq_eq a b h) eqBB_eq)))
    (eqL_eq eqBB eqBB_eq)

/-- All regions of all restrictions with l stars. -/
def allTR (k n l : Nat) (Ds : List DNF) : List ((List (Option Bool) × List (Nat × Bool)) × List Bool) :=
  bindL (VK n l) (fun v => (regs k Ds (get v)).map (fun pm => ((v, pm.1), pm.2)))

theorem mem_allTR (k n l : Nat) (Ds : List DNF) (x : (List (Option Bool) × List (Nat × Bool)) × List Bool)
    (h : x ∈ allTR k n l Ds) : x.1.1 ∈ VK n l /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1) := by
  obtain ⟨v, hv, hx⟩ := mem_bindL _ x _ h
  obtain ⟨pm, hpm, e⟩ := mem_map_inv _ _ x hx
  rw [e]
  exact And.intro hv hpm

theorem allTR_nodup (k n l : Nat) (Ds : List DNF) : NodupB eqTR (allTR k n l Ds) := by
  refine nodupB_of_dist eqTR eqTR_eq _ ?_
  refine dist_bindL _ _ (dist_of_nodupB _ (eqL_refl eqOB eqOB_refl) _ (vk_nodup n l)) (fun v _ => ?_) ?_
  · refine dist_map _ _ (fun x y _ _ e => ?_) (regs_dist k Ds (get v))
    have e1 : x.1 = y.1 := congrArg (fun z => z.1.2) e
    have e2 : x.2 = y.2 := congrArg (fun z => z.2) e
    have e3 : x = (x.1, x.2) := rfl
    have e4 : y = (y.1, y.2) := rfl
    rw [e3, e4, e1, e2]
  · intro v1 v2 a b _ _ ha hb eab
    obtain ⟨p1, _, e1⟩ := mem_map_inv _ _ a ha
    obtain ⟨p2, _, e2⟩ := mem_map_inv _ _ b hb
    rw [e1, e2] at eab
    exact congrArg (fun z => z.1.1) eab

/-- A region path has at most as many steps as the restriction has stars. -/
theorem path_le (Ds : List DNF) (k n l : Nat) (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < n)
    (v : List (Option Bool)) (hv : v ∈ VK n l) (pm : List (Nat × Bool) × List Bool) (hr : pm ∈ regs k Ds (get v)) :
    pm.1.length <= l := by
  obtain ⟨bss, hc, hp, _, _, ha, hvars, _, _⟩ := reg_chain k Ds (get v) pm hr hcs
  have hf := reg_follows (fun _ => Found.Pnp339.DT.leaf false) k Ds (get v) pm hr
  have hnf := seqT_good (fun _ => Found.Pnp339.DT.leaf false) (fun _ => ⟨false, rfl⟩) (sel Ds pm.2) (get v) pm.1 _ hf
  have hsd := vk_sound n l v hv
  have hd : DistV (allBS bss) := by rw [ha]; exact nf_dist pm.1 _ hnf
  have hlt : forall u, u ∈ allBS bss -> u < n := fun u hu => by
    obtain ⟨D, hD, tm, htm, hut⟩ := hvars u hu
    exact hn D hD tm htm u hut
  have hst := codeS_stars (sel Ds pm.2) v n hsd.1 bss hc hd hlt
  rw [ha, fsts_len, hsd.2] at hst
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hst)

/-- The total number of regions. -/
theorem regions_total (Ds : List DNF) (k l d w t : Nat) (hlt : l < (k + 1) * (t + 1))
    (hA : 1 <= 16 * w * l) (h2 : 2 * (16 * w * l) <= d)
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w) :
    (allTR k (l + d) l Ds).length <= 2 * (cnt Ds.length t * cR (l + d) l) := by
  have hle : forall x, x ∈ allTR k (l + d) l Ds -> x.1.2.length <= l := fun x hx => by
    have hm := mem_allTR k (l + d) l Ds x hx
    exact path_le Ds k (l + d) l hcs hn x.1.1 hm.1 (x.1.2, x.2) hm.2
  rw [len_le_split (fun x => x.1.2.length) l _ hle]
  refine geom_total _ _ l (fun s hs => ?_)
  obtain ⟨k0, hk0⟩ := Nat.le.dest hs
  have e1 : l + d = k0 + s + d := by rw [← hk0, Nat.add_comm s k0]
  have e2 : l = k0 + s := by rw [← hk0, Nat.add_comm s k0]
  have hst : s < (k + 1) * (t + 1) := Nat.lt_of_le_of_lt hs hlt
  have hr := region_ratio Ds k0 s d w k t hst hcs (by rw [← e1]; exact hn) hw
    (filtB (fun x => Nat.beq x.1.2.length s) (allTR k (l + d) l Ds))
    (nodup_filtB _ _ _ (allTR_nodup k (l + d) l Ds)) (fun x hx => by
      have hm := mem_filtB _ _ x hx
      have hm2 := mem_allTR k (l + d) l Ds x hm.1
      refine ⟨?_, hm2.2, Found.Pnp329.beq_eq _ _ hm.2⟩
      have h0 := hm2.1
      rw [e1, e2] at h0
      exact h0)
  rw [← e2] at hr
  have hr2 : (filtB (fun x => Nat.beq x.1.2.length s) (allTR k (l + d) l Ds)).length * d ^ s <=
      (cnt Ds.length t * cR (l + d) l) * (16 * w * l) ^ s := by
    rw [← assoc3]; exact hr
  exact ratio_half _ _ _ d s hA h2 hr2

end Found.Pnp454

#print axioms Found.Pnp454.len_filt_cons
#print axioms Found.Pnp454.zero_sum
#print axioms Found.Pnp454.sumTo_congr
#print axioms Found.Pnp454.assoc3
#print axioms Found.Pnp454.beq_ne
#print axioms Found.Pnp454.sumTo_bump0
#print axioms Found.Pnp454.sumTo_bump
#print axioms Found.Pnp454.len_le_split
#print axioms Found.Pnp454.dist_of_nodupB
#print axioms Found.Pnp454.eqTR_eq
#print axioms Found.Pnp454.mem_allTR
#print axioms Found.Pnp454.allTR_nodup
#print axioms Found.Pnp454.beq_ne'
#print axioms Found.Pnp454.path_le
#print axioms Found.Pnp454.regions_total
