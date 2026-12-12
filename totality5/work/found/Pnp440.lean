/-
  T330 piece 440. found/Pnp440 -- the extended switching lemma for a sequence of DNFs in counting
  form (route W, algorithmic side: fourteenth counting piece of the extended switching lemma).

  A restriction under which the canonical tree of a sequence D_1, ..., D_m (Pnp426.seqT, ending in
  leaves) has height at least s has a path of length s (Pnp341.long_path), hence block chains with
  s answers (Pnp438.path_chainS), so it is bad along the sequence in the sense of Pnp439.BadS0
  (bad0_of_ht). With the union count of Pnp439 and the ratio of Pnp374.cr_ratio, for l = k + s stars
  among n = l + d variables:
      #{rho : height of seqT >= s} * d^s <= 2^m * cR n l * (16 w l)^s          (switchingS),
  that is, a random restriction with l stars leaves the common tree of the m DNFs of height at
  least s with probability at most 2^m (16 w l / d)^s (Impagliazzo--Matthews--Paturi 2012,
  Corollary 1.5, with the constants of this chain).
    * bad0_of_ht, bad_countT, a1, a2, switchingS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp439
import found.Pnp374
import lib.Semi

namespace Found.Pnp440

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp340 (ht)
open Found.Pnp341 (long_path)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR vk_nodup)
open Found.Pnp373 (filtB mem_filtB nodup_filtB)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp426 (seqT)
open Found.Pnp438 (path_chainS)
open Found.Pnp439 (BadS0 bad_count_all)

/-- Height at least s along a sequence gives a bad restriction. -/
theorem bad0_of_ht (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (n s : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (v : List (Option Bool)) (hb : s <= ht (seqT h Ds (get v))) : BadS0 Ds n s v := by
  obtain ⟨p, hpl, T', hf⟩ := long_path s (seqT h Ds (get v)) hb
  obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt⟩ := path_chainS h hh Ds n hcs hn (get v) p T' hf
  exact ⟨bss, hc, hp, hs, hd, by rw [hl, hpl], ha, hlt⟩

/-- The count for the trees of a sequence. -/
theorem bad_countT (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (n k s w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK n (k + s))).length <=
      2 ^ Ds.length * (cR n k * (w * 4 * 2) ^ s) :=
  bad_count_all Ds n k s w hw _ (nodup_filtB _ _ _ (vk_nodup n (k + s))) (fun v hv =>
    And.intro (mem_filtB _ _ v hv).1
      (bad0_of_ht h hh Ds n s hcs hn v (Nat.le_of_ble_eq_true (mem_filtB _ _ v hv).2)))

theorem a1 (P C Q D : Nat) : P * (C * Q) * D = P * (Q * (C * D)) := by lib_nat
theorem a2 (P Q R E : Nat) : P * (Q * (R * E)) = P * (E * (Q * R)) := by lib_nat

/-- The extended switching lemma in counting form. -/
theorem switchingS (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (k s d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK (k + s + d) (k + s))).length * d ^ s <=
      2 ^ Ds.length * (cR (k + s + d) (k + s) * (16 * w * (k + s)) ^ s) := by
  have hb := bad_countT h hh Ds (k + s + d) k s w hcs hn hw
  have hr := cr_ratio (k + s + d) d s k (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  rw [a1 (2 ^ Ds.length) (cR (k + s + d) k) ((w * 4 * 2) ^ s) (d ^ s)] at h1
  have h2 := Nat.mul_le_mul_left (2 ^ Ds.length) (Nat.mul_le_mul_left ((w * 4 * 2) ^ s) hr)
  rw [a2 (2 ^ Ds.length) ((w * 4 * 2) ^ s) ((2 * (k + s)) ^ s) (cR (k + s + d) (k + s))] at h2
  have e8 : 16 * w * (k + s) = (w * 4 * 2) * (2 * (k + s)) := by lib_nat
  rw [e8, mul_pow']
  exact Nat.le_trans h1 h2

end Found.Pnp440

#print axioms Found.Pnp440.bad0_of_ht
#print axioms Found.Pnp440.bad_countT
#print axioms Found.Pnp440.a1
#print axioms Found.Pnp440.a2
#print axioms Found.Pnp440.switchingS
