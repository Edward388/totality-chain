/-
  T330 piece 443. found/Pnp443 -- the union over targeted subsequences when every targeted DNF
  contributes at least c answers (route W, algorithmic side: seventeenth counting piece of the
  extended switching lemma).

  In the switching algorithm of Impagliazzo, Matthews and Paturi (2012, Lemma 3.3) a DNF is targeted
  when its canonical tree has a path longer than k, and the bad event is a path of the tree of the
  targeted DNFs in which each of them contributes at least k + 1 variables. Then at most s / (k+1)
  DNFs are targeted on a path of length s, and the union over targeted sets costs
  sum_{t <= s/(k+1)} C(m, t) instead of 2^m. Here: if every nonempty block list of the chains has at
  least c answers (WideS c), the mask has at most t entries true whenever c * t >= ... precisely,
  c * trues <= s (trues_wide), so for any t with s < c * (t + 1) the mask lies in BLc m t
  (Pnp442), and
      #bad(n, k + s) <= cnt m t * (cR n k * (8 w)^s)            (bad_count_wide),
  with cnt m t <= (m+1)^t (Pnp442.cnt_le).
    * WideS, wide_fz, pis_wide, trues_wide, le_of_mul_lt, BadSc, badS_selW, bad_count_wide.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp442

namespace Found.Pnp443

open Found.Pnp337 (DNF)
open Found.Pnp362 (Blocks pis)
open Found.Pnp365 (get)
open Found.Pnp366 (DistV)
open Found.Pnp364 (fsts)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_app)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl)
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp434 (QL len_ql)
open Found.Pnp435 (PBS)
open Found.Pnp436 (SzS)
open Found.Pnp438 (BadS RelS bad_relS eqQ eqQ_eq eqQ_refl relS_inj)
open Found.Pnp439 (nz fz sel pmask chainS_sel pbs_fz szS_sel neS_fz pisS_fz allBS_fz sel_mem len_pmask
  eqBL)
open Found.Pnp442 (trues BLc cnt len_blc_cnt mem_blc trues_pmask)

/-- Every nonempty block list has at least c answers. -/
def WideS (c : Nat) : List Blocks -> Prop
  | [] => True
  | bs :: bss => (nz bs = true -> c <= (pis bs).length) /\ WideS c bss

theorem wide_fz (c : Nat) : forall bss : List Blocks, WideS c bss ->
    c * (fz bss).length <= (pisS (fz bss)).length
  | [], _ => Nat.le_refl _
  | bs :: bss, h => by
    have h' : (nz bs = true -> c <= (pis bs).length) /\ WideS c bss := h
    have ih := wide_fz c bss h'.2
    show c * (match nz bs with
      | true => bs :: fz bss
      | false => fz bss).length <= (pisS (match nz bs with
      | true => bs :: fz bss
      | false => fz bss)).length
    cases e : nz bs with
    | true =>
      show c * ((fz bss).length + 1) <= (pis bs ++ pisS (fz bss)).length
      rw [len_app]
      show c * (fz bss).length + c <= (pis bs).length + (pisS (fz bss)).length
      rw [Nat.add_comm (c * (fz bss).length) c]
      exact Nat.add_le_add (h'.1 e) ih
    | false => exact ih

theorem trues_wide (Ds : List DNF) (c : Nat) (bss : List Blocks) (hw : WideS c bss) :
    c * trues (pmask Ds bss) <= (pisS bss).length := by
  have h1 := Nat.mul_le_mul_left c (trues_pmask Ds bss)
  have h2 := wide_fz c bss hw
  rw [pisS_fz] at h2
  exact Nat.le_trans h1 h2

theorem le_of_mul_lt (c a t s : Nat) (h1 : c * a <= s) (h2 : s < c * (t + 1)) : a <= t := by
  cases Nat.lt_or_ge t a with
  | inr h => exact h
  | inl h =>
    have h3 : c * (t + 1) <= c * a := Nat.mul_le_mul_left c h
    exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 h1)) (Nat.lt_irrefl s)

/-- Bad along a sequence with every contributing DNF contributing at least c answers. -/
def BadSc (Ds : List DNF) (n s c : Nat) (v : List (Option Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get v) bss /\ PBS bss /\ SzS Ds bss /\
    DistV (allBS bss) /\ (pisS bss).length = s /\ allBS bss = fsts (pisS bss) /\
    (forall u, u ∈ allBS bss -> u < n) /\ WideS c bss

theorem badS_selW (Ds : List DNF) (n s c t : Nat) (hst : s < c * (t + 1)) (v : List (Option Bool))
    (h : BadSc Ds n s c v) :
    Exists fun mk : List Bool => mk ∈ BLc Ds.length t /\ BadS (sel Ds mk) n s v := by
  obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt, hw⟩ := h
  have ht : trues (pmask Ds bss) <= t := by
    have h1 := trues_wide Ds c bss hw
    rw [hl] at h1
    exact le_of_mul_lt c _ t s h1 hst
  have hm := mem_blc (pmask Ds bss) t ht
  rw [len_pmask] at hm
  refine ⟨pmask Ds bss, hm, fz bss, chainS_sel Ds bss (get v) hc, pbs_fz bss hp, szS_sel Ds bss hs,
    neS_fz bss, ?_, ?_, ?_, ?_⟩
  · rw [allBS_fz]; exact hd
  · rw [pisS_fz]; exact hl
  · rw [allBS_fz, pisS_fz]; exact ha
  · rw [allBS_fz]; exact hlt

/-- The count with the union over targeted subsequences of at most t DNFs. -/
theorem bad_count_wide (Ds : List DNF) (n k s w c t : Nat) (hst : s < c * (t + 1))
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List (List (Option Bool))) (hL : NodupB (eqL eqOB) L)
    (hb : forall v, v ∈ L -> v ∈ VK n (k + s) /\ BadSc Ds n s c v) :
    L.length <= cnt Ds.length t * (cR n k * (w * 4 * 2) ^ s) := by
  rw [← len_blc_cnt Ds.length t, ← len_vk n k, ← len_ql w s, Nat.mul_comm (VK n k).length,
    ← len_prodL (VK n k) (QL w s), ← len_prodL (prodL (VK n k) (QL w s)) (BLc Ds.length t)]
  refine rel_le (eqL eqOB) (eqP eqBL (eqP (eqL eqQ) (eqL eqOB)))
    (eqL_refl eqOB eqOB_refl)
    (eqP_eq eqBL _ (eqL_eq eqBB eqBB_eq) (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq)))
    (eqP_refl eqBL _ (eqL_refl eqBB eqBB_refl)
      (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl)))
    (fun v mm => mm.1 ∈ BLc Ds.length t /\ RelS (sel Ds mm.1) n v mm.2) L _ hL (fun v hv => ?_) ?_
  · obtain ⟨mk, hmk, hbad⟩ := badS_selW Ds n s c t hst v (hb v hv).2
    obtain ⟨m2, hm2, hR⟩ := bad_relS (sel Ds mk) n k s w (fun D hD => hw D (sel_mem D Ds mk hD)) v
      (hb v hv).1 hbad
    exact ⟨(mk, m2), mem_prodL _ m2 hm2 (BLc Ds.length t) mk hmk, hmk, hR⟩
  · intro a b mm ha hb' hRa hRb
    exact relS_inj (sel Ds mm.1) n a b mm.2 (vk_sound n (k + s) a (hb a ha).1).1
      (vk_sound n (k + s) b (hb b hb').1).1 hRa.2 hRb.2

end Found.Pnp443

#print axioms Found.Pnp443.wide_fz
#print axioms Found.Pnp443.trues_wide
#print axioms Found.Pnp443.le_of_mul_lt
#print axioms Found.Pnp443.badS_selW
#print axioms Found.Pnp443.bad_count_wide
