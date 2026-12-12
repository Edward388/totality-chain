/-
  T330 piece 565. found/Pnp565 -- counting bad pairs (restriction, path) over a sequence where some
  DNFs contribute nothing (route W, algorithmic side: Pnp439 for pairs).

  BadP0 is Pnp564.BadP without the condition that every DNF contributes. Dropping the empty block
  lists (Pnp439.fz, mask pmask, selection sel) gives a bad pair over the subsequence picked by one
  of the 2^m masks with the same path (badP_sel), so
      #{(v, p) bad} <= 2^m * cR n k * (8 w)^s                       (bad_count_allP).
    * BadP0, badP_sel, bad_count_allP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp564

namespace Found.Pnp565

open Found.Pnp337 (DNF)
open Found.Pnp343 (NF)
open Found.Pnp362 (Blocks)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get)
open Found.Pnp366 (DistV)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl)
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp434 (QL len_ql)
open Found.Pnp435 (PBS)
open Found.Pnp436 (SzS)
open Found.Pnp438 (eqQ eqQ_eq eqQ_refl)
open Found.Pnp439 (fz sel pmask BL len_bl mem_bl len_pmask p2_pow chainS_sel pbs_fz szS_sel neS_fz pisS_fz
  allBS_fz sel_mem eqBL)
open Found.Pnp564 (eqNB eqNB_eq eqNB_refl BadP RelP bad_relP relP_inj)

/-- A bad pair, DNFs allowed to contribute nothing. -/
def BadP0 (Ds : List DNF) (n s : Nat) (x : List (Option Bool) × List (Nat × Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get x.1) bss /\ PBS bss /\ SzS Ds bss /\
    DistV (allBS bss) /\ (pisS bss).length = s /\ allBS bss = fsts (pisS bss) /\
    (forall u, u ∈ allBS bss -> u < n) /\ NF (get x.1) (pisS bss) /\ pisS bss = x.2

theorem badP_sel (Ds : List DNF) (n s : Nat) (x : List (Option Bool) × List (Nat × Bool)) (h : BadP0 Ds n s x) :
    Exists fun mk : List Bool => mk ∈ BL Ds.length /\ BadP (sel Ds mk) n s x := by
  obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt, hnf, hpx⟩ := h
  have hm := mem_bl (pmask Ds bss)
  rw [len_pmask] at hm
  refine ⟨pmask Ds bss, hm, fz bss, chainS_sel Ds bss (get x.1) hc, pbs_fz bss hp, szS_sel Ds bss hs,
    neS_fz bss, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [allBS_fz]; exact hd
  · rw [pisS_fz]; exact hl
  · rw [allBS_fz, pisS_fz]; exact ha
  · rw [allBS_fz]; exact hlt
  · rw [pisS_fz]; exact hnf
  · rw [pisS_fz]; exact hpx

/-- Bad pairs over a sequence of m DNFs are at most 2^m cR n k (8 w)^s. -/
theorem bad_count_allP (Ds : List DNF) (n k s w : Nat)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (L : List (List (Option Bool) × List (Nat × Bool))) (hL : NodupB (eqP (eqL eqOB) (eqL eqNB)) L)
    (hb : forall x, x ∈ L -> x.1 ∈ VK n (k + s) /\ BadP0 Ds n s x) :
    L.length <= 2 ^ Ds.length * (cR n k * (w * 4 * 2) ^ s) := by
  rw [← p2_pow Ds.length, ← len_bl Ds.length, ← len_vk n k, ← len_ql w s, Nat.mul_comm (VK n k).length,
    ← len_prodL (VK n k) (QL w s), ← len_prodL (prodL (VK n k) (QL w s)) (BL Ds.length)]
  refine rel_le (eqP (eqL eqOB) (eqL eqNB)) (eqP eqBL (eqP (eqL eqQ) (eqL eqOB)))
    (eqP_refl (eqL eqOB) (eqL eqNB) (eqL_refl eqOB eqOB_refl) (eqL_refl eqNB eqNB_refl))
    (eqP_eq eqBL _ (eqL_eq eqBB eqBB_eq) (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq)))
    (eqP_refl eqBL _ (eqL_refl eqBB eqBB_refl)
      (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl)))
    (fun x mm => mm.1 ∈ BL Ds.length /\ RelP (sel Ds mm.1) n x mm.2) L _ hL (fun x hx => ?_) ?_
  · obtain ⟨mk, hmk, hbad⟩ := badP_sel Ds n s x (hb x hx).2
    obtain ⟨m2, hm2, hR⟩ := bad_relP (sel Ds mk) n k s w (fun D hD => hw D (sel_mem D Ds mk hD)) x
      (hb x hx).1 hbad
    exact ⟨(mk, m2), mem_prodL _ m2 hm2 (BL Ds.length) mk hmk, hmk, hR⟩
  · intro a b mm ha hb' hRa hRb
    exact relP_inj (sel Ds mm.1) n a b mm.2 (vk_sound n (k + s) a.1 (hb a ha).1).1
      (vk_sound n (k + s) b.1 (hb b hb').1).1 hRa.2 hRb.2

end Found.Pnp565

#print axioms Found.Pnp565.badP_sel
#print axioms Found.Pnp565.bad_count_allP
