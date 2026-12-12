/-
  T330 piece 562. found/Pnp562 -- the extended switching lemma for the adaptive partial tree
  (route W, algorithmic side: how often the adaptive tree of Pnp551 is tall).

  A path of the adaptive tree gives block chains (Pnp561.seqK_chain2) with distinct, free variables
  (its paths are NF, Pnp551.seqK_good), so height at least s makes the restriction bad along the
  sequence (bad0_of_htK) and the count of Pnp440 holds for the adaptive tree as well
  (switchingK): for l = k + s stars among k + s + d variables,
      #{rho : height of seqK >= s} * d^s <= 2^m * cR (k+s+d) (k+s) * (16 w (k+s))^s.
    * path_chainK, bad0_of_htK, bad_countK, switchingK.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp561
import found.Pnp440
import lib.Semi

namespace Found.Pnp562

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp340 (ht)
open Found.Pnp341 (Follows long_path)
open Found.Pnp350 (Cst)
open Found.Pnp362 (Blocks)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get)
open Found.Pnp366 (DistV)
open Found.Pnp367 (nf_dist)
open Found.Pnp369 (VK cR vk_nodup)
open Found.Pnp373 (filtB mem_filtB nodup_filtB)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp435 (PBS)
open Found.Pnp436 (SzS)
open Found.Pnp439 (BadS0 bad_count_all)
open Found.Pnp440 (a1 a2)
open Found.Pnp551 (seqK seqK_good)
open Found.Pnp561 (seqK_chain2)

theorem path_chainK (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k : Nat) (Ds : List DNF) (n : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT) (hf : Follows p (seqK h k Ds rho) T') :
    Exists fun bss : List Blocks => ChainS Ds rho bss /\ PBS bss /\ SzS Ds bss /\
      DistV (allBS bss) /\ (pisS bss).length = p.length /\ allBS bss = fsts (pisS bss) /\
      (forall u, u ∈ allBS bss -> u < n) := by
  obtain ⟨bss, hc, hp, hpb, hsz, ha, hv⟩ := seqK_chain2 h hh k Ds rho p T' hcs hf
  have hnf := seqK_good h hh k Ds rho p T' hf
  refine ⟨bss, hc, hpb, hsz, ?_, by rw [hp], by rw [hp]; exact ha, fun u hu => ?_⟩
  · rw [ha]; exact nf_dist p rho hnf
  · obtain ⟨D, hD, t, ht', hut⟩ := hv u hu
    exact hn D hD t ht' u hut

/-- Height at least s of the adaptive tree gives a bad restriction. -/
theorem bad0_of_htK (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k : Nat) (Ds : List DNF) (n s : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (v : List (Option Bool)) (hb : s <= ht (seqK h k Ds (get v))) : BadS0 Ds n s v := by
  obtain ⟨p, hpl, T', hf⟩ := long_path s (seqK h k Ds (get v)) hb
  obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt⟩ := path_chainK h hh k Ds n hcs hn (get v) p T' hf
  exact ⟨bss, hc, hp, hs, hd, by rw [hl, hpl], ha, hlt⟩

theorem bad_countK (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (kk : Nat) (Ds : List DNF) (n k s w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (seqK h kk Ds (get v)))) (VK n (k + s))).length <=
      2 ^ Ds.length * (cR n k * (w * 4 * 2) ^ s) :=
  bad_count_all Ds n k s w hw _ (nodup_filtB _ _ _ (vk_nodup n (k + s))) (fun v hv =>
    And.intro (mem_filtB _ _ v hv).1
      (bad0_of_htK h hh kk Ds n s hcs hn v (Found.Pnp551.ble_le _ _ (mem_filtB _ _ v hv).2)))

/-- The extended switching lemma in counting form for the adaptive tree. -/
theorem switchingK (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (kk : Nat) (Ds : List DNF) (k s d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (seqK h kk Ds (get v)))) (VK (k + s + d) (k + s))).length * d ^ s <=
      2 ^ Ds.length * (cR (k + s + d) (k + s) * (16 * w * (k + s)) ^ s) := by
  have hb := bad_countK h hh kk Ds (k + s + d) k s w hcs hn hw
  have hr := cr_ratio (k + s + d) d s k (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  rw [a1 (2 ^ Ds.length) (cR (k + s + d) k) ((w * 4 * 2) ^ s) (d ^ s)] at h1
  have h2 := Nat.mul_le_mul_left (2 ^ Ds.length) (Nat.mul_le_mul_left ((w * 4 * 2) ^ s) hr)
  rw [a2 (2 ^ Ds.length) ((w * 4 * 2) ^ s) ((2 * (k + s)) ^ s) (cR (k + s + d) (k + s))] at h2
  have e8 : 16 * w * (k + s) = (w * 4 * 2) * (2 * (k + s)) := by lib_nat
  rw [e8, mul_pow']
  exact Nat.le_trans h1 h2

end Found.Pnp562

#print axioms Found.Pnp562.path_chainK
#print axioms Found.Pnp562.bad0_of_htK
#print axioms Found.Pnp562.bad_countK
#print axioms Found.Pnp562.switchingK
