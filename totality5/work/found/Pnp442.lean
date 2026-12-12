/-
  T330 piece 442. found/Pnp442 -- the union over subsequences costs (m+1)^s, not 2^m (route W,
  algorithmic side: sixteenth counting piece of the extended switching lemma).

  In Pnp439 the subsequence of DNFs that contribute a block is named by one of all 2^m masks. But
  every DNF that contributes a block contributes at least one answer (PB), so the mask of a chain
  with s answers has at most s entries true (trues_pmask, len_le_pis). The masks of length m with at
  most t entries true (BLc m t) number at most (m+1)^t (len_blc), and
      #bad(n, k + s) <= (m+1)^s * (cR n k * (8 w)^s)                               (bad_count_poly),
  so with l = k + s stars among n = l + d variables
      #{rho : height of seqT >= s} * d^s <= cR n l * (16 (m+1) w l)^s                (switchingP),
  and a good restriction exists when (16 (m+1) w l)^s < d^s (good_seqP).
    * trues, BLc, cnt, len_blc_cnt, pow_mono', cnt_le, mem_blc, trues_pmask, len_le_pis;
    * bad_count_poly, switchingP, good_seqP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp441

namespace Found.Pnp442

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp340 (ht)
open Found.Pnp350 (Cst)
open Found.Pnp362 (Blocks pis)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_app
  len_map mem_map')
open Found.Pnp362 (mem_app_l mem_app_r)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound vk_nodup)
open Found.Pnp370 (PB)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl filtB mem_filtB nodup_filtB)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp377 (exists_fail cr_pos lt_of_ble_false)
open Found.Pnp426 (seqT)
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp434 (QL len_ql)
open Found.Pnp435 (PBS)
open Found.Pnp436 (SzS)
open Found.Pnp438 (NeS BadS RelS bad_relS eqQ eqQ_eq eqQ_refl relS_inj)
open Found.Pnp439 (nz fz sel pmask chainS_sel pbs_fz szS_sel neS_fz pisS_fz allBS_fz sel_mem len_pmask
  BadS0 nz_false eqBL)
open Found.Pnp440 (bad0_of_ht a1 a2)
open Found.Pnp441 (e1)

/-- Number of entries true. -/
def trues : List Bool -> Nat
  | [] => 0
  | true :: l => trues l + 1
  | false :: l => trues l

/-- Masks of length m with at most t entries true. -/
def BLc : Nat -> Nat -> List (List Bool)
  | 0, _ => [[]]
  | m + 1, 0 => (BLc m 0).map (List.cons false)
  | m + 1, t + 1 => (BLc m (t + 1)).map (List.cons false) ++ (BLc m t).map (List.cons true)

def cnt : Nat -> Nat -> Nat
  | 0, _ => 1
  | m + 1, 0 => cnt m 0
  | m + 1, t + 1 => cnt m (t + 1) + cnt m t

theorem len_blc_cnt : forall m t : Nat, (BLc m t).length = cnt m t
  | 0, _ => rfl
  | m + 1, 0 => by
    show ((BLc m 0).map (List.cons false)).length = cnt m 0
    rw [len_map, len_blc_cnt m 0]
  | m + 1, t + 1 => by
    show ((BLc m (t + 1)).map (List.cons false) ++ (BLc m t).map (List.cons true)).length =
      cnt m (t + 1) + cnt m t
    rw [len_app, len_map, len_map, len_blc_cnt m (t + 1), len_blc_cnt m t]

theorem pow_mono' (a b : Nat) (h : a <= b) : forall R : Nat, a ^ R <= b ^ R
  | 0 => Nat.le_refl 1
  | R + 1 => Nat.mul_le_mul (pow_mono' a b h R) h

theorem one_le_pow (b : Nat) (hb : 1 <= b) : forall R : Nat, 1 <= b ^ R
  | 0 => Nat.le_refl 1
  | R + 1 => Nat.mul_le_mul (one_le_pow b hb R) hb

theorem cnt_le : forall m t : Nat, cnt m t <= (m + 1) ^ t
  | 0, t => one_le_pow 1 (Nat.le_refl 1) t
  | m + 1, 0 => cnt_le m 0
  | m + 1, t + 1 => by
    show cnt m (t + 1) + cnt m t <= (m + 1 + 1) ^ t * (m + 1 + 1)
    have h1 := cnt_le m (t + 1)
    have h2 := cnt_le m t
    have h3 : (m + 1) ^ t <= (m + 1 + 1) ^ t := pow_mono' _ _ (Nat.le_succ _) t
    have h4 : cnt m (t + 1) + cnt m t <= (m + 1) ^ t * (m + 1) + (m + 1 + 1) ^ t := by
      exact Nat.add_le_add h1 (Nat.le_trans h2 h3)
    have h5 : (m + 1) ^ t * (m + 1) <= (m + 1 + 1) ^ t * (m + 1) := Nat.mul_le_mul_right _ h3
    exact Nat.le_trans h4 (Nat.add_le_add_right h5 _)

theorem mem_blc : forall (l : List Bool) (t : Nat), trues l <= t -> l ∈ BLc l.length t
  | [], _, _ => List.Mem.head _
  | false :: l, 0, h => mem_map' (List.cons false) _ l (mem_blc l 0 h)
  | false :: l, t + 1, h => mem_app_l _ _ (mem_map' (List.cons false) _ l (mem_blc l (t + 1) h))
  | true :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | true :: l, t + 1, h => mem_app_r _ _ (mem_map' (List.cons true) _ l (mem_blc l t (Nat.le_of_succ_le_succ h)))

theorem trues_pmask : forall (Ds : List DNF) (bss : List Blocks), trues (pmask Ds bss) <= (fz bss).length
  | [], _ => Nat.zero_le _
  | _ :: Ds, [] => trues_pmask Ds []
  | _ :: Ds, bs :: bss => by
    show trues (nz bs :: pmask Ds bss) <= (match nz bs with
      | true => bs :: fz bss
      | false => fz bss).length
    cases nz bs with
    | true => exact Nat.succ_le_succ (trues_pmask Ds bss)
    | false => exact trues_pmask Ds bss

theorem len_le_pis : forall bss : List Blocks, PBS bss -> NeS bss -> bss.length <= (pisS bss).length
  | [], _, _ => Nat.le_refl 0
  | [] :: _, _, hn => absurd hn.1 (Nat.not_succ_le_zero 0)
  | ((t, S, pi) :: bs) :: bss, hp, hn => by
    have hp' : PB ((t, S, pi) :: bs) /\ PBS bss := hp
    have ih := len_le_pis bss hp'.2 hn.2
    cases pi with
    | nil => exact False.elim (hp'.1.2.1 rfl)
    | cons _ q =>
      show bss.length + 1 <= ((q ++ pis bs) ++ pisS bss).length + 1
      refine Nat.succ_le_succ (Nat.le_trans ih ?_)
      rw [len_app]
      exact Nat.le_add_left _ _

theorem badS_selP (Ds : List DNF) (n s : Nat) (v : List (Option Bool)) (h : BadS0 Ds n s v) :
    Exists fun mk : List Bool => mk ∈ BLc Ds.length s /\ BadS (sel Ds mk) n s v := by
  obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt⟩ := h
  have ht : trues (pmask Ds bss) <= s := by
    have h1 := trues_pmask Ds bss
    have h2 := len_le_pis (fz bss) (pbs_fz bss hp) (neS_fz bss)
    rw [pisS_fz, hl] at h2
    exact Nat.le_trans h1 h2
  have hm := mem_blc (pmask Ds bss) s ht
  rw [len_pmask] at hm
  refine ⟨pmask Ds bss, hm, fz bss, chainS_sel Ds bss (get v) hc, pbs_fz bss hp, szS_sel Ds bss hs,
    neS_fz bss, ?_, ?_, ?_, ?_⟩
  · rw [allBS_fz]; exact hd
  · rw [pisS_fz]; exact hl
  · rw [allBS_fz, pisS_fz]; exact ha
  · rw [allBS_fz]; exact hlt

/-- The count with the union over subsequences of at most s DNFs. -/
theorem bad_count_poly (Ds : List DNF) (n k s w : Nat)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (L : List (List (Option Bool))) (hL : NodupB (eqL eqOB) L)
    (hb : forall v, v ∈ L -> v ∈ VK n (k + s) /\ BadS0 Ds n s v) :
    L.length <= (Ds.length + 1) ^ s * (cR n k * (w * 4 * 2) ^ s) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (cnt_le Ds.length s))
  rw [← len_blc_cnt Ds.length s, ← len_vk n k, ← len_ql w s, Nat.mul_comm (VK n k).length,
    ← len_prodL (VK n k) (QL w s), ← len_prodL (prodL (VK n k) (QL w s)) (BLc Ds.length s)]
  refine rel_le (eqL eqOB) (eqP eqBL (eqP (eqL eqQ) (eqL eqOB)))
    (eqL_refl eqOB eqOB_refl)
    (eqP_eq eqBL _ (eqL_eq eqBB eqBB_eq) (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq)))
    (eqP_refl eqBL _ (eqL_refl eqBB eqBB_refl)
      (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl)))
    (fun v mm => mm.1 ∈ BLc Ds.length s /\ RelS (sel Ds mm.1) n v mm.2) L _ hL (fun v hv => ?_) ?_
  · obtain ⟨mk, hmk, hbad⟩ := badS_selP Ds n s v (hb v hv).2
    obtain ⟨m2, hm2, hR⟩ := bad_relS (sel Ds mk) n k s w (fun D hD => hw D (sel_mem D Ds mk hD)) v
      (hb v hv).1 hbad
    exact ⟨(mk, m2), mem_prodL _ m2 hm2 (BLc Ds.length s) mk hmk, hmk, hR⟩
  · intro a b mm ha hb' hRa hRb
    exact relS_inj (sel Ds mm.1) n a b mm.2 (vk_sound n (k + s) a (hb a ha).1).1
      (vk_sound n (k + s) b (hb b hb').1).1 hRa.2 hRb.2

/-- The extended switching lemma with the factor (m+1)^s. -/
theorem switchingP (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (k s d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK (k + s + d) (k + s))).length * d ^ s <=
      cR (k + s + d) (k + s) * (16 * (Ds.length + 1) * w * (k + s)) ^ s := by
  have hb := bad_count_poly Ds (k + s + d) k s w hw _ (nodup_filtB _ _ _ (vk_nodup (k + s + d) (k + s)))
    (fun v hv => And.intro (mem_filtB _ _ v hv).1
      (bad0_of_ht h hh Ds (k + s + d) s hcs hn v (Nat.le_of_ble_eq_true (mem_filtB _ _ v hv).2)))
  have hr := cr_ratio (k + s + d) d s k (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  rw [a1 ((Ds.length + 1) ^ s) (cR (k + s + d) k) ((w * 4 * 2) ^ s) (d ^ s)] at h1
  have h2 := Nat.mul_le_mul_left ((Ds.length + 1) ^ s) (Nat.mul_le_mul_left ((w * 4 * 2) ^ s) hr)
  rw [a2 ((Ds.length + 1) ^ s) ((w * 4 * 2) ^ s) ((2 * (k + s)) ^ s) (cR (k + s + d) (k + s))] at h2
  rw [e1 ((Ds.length + 1) ^ s) (cR (k + s + d) (k + s)) ((w * 4 * 2) ^ s * (2 * (k + s)) ^ s)] at h2
  have e8 : 16 * (Ds.length + 1) * w * (k + s) = (Ds.length + 1) * ((w * 4 * 2) * (2 * (k + s))) := by
    lib_nat
  rw [e8, mul_pow', mul_pow']
  exact Nat.le_trans h1 h2

/-- A good restriction exists when (16 (m+1) w l)^s < d^s. -/
theorem good_seqP (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (k s d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (hsmall : (16 * (Ds.length + 1) * w * (k + s)) ^ s < d ^ s) :
    Exists fun v : List (Option Bool) => v.length = k + s + d /\ v ∈ VK (k + s + d) (k + s) /\
      ht (seqT h Ds (get v)) < s := by
  have hl := switchingP h hh Ds k s d w hcs hn hw
  have hc := cr_pos (k + s + d) (k + s) (Nat.le_add_right _ _)
  have hlt : (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK (k + s + d) (k + s))).length <
      (VK (k + s + d) (k + s)).length := by
    rw [len_vk]
    cases Nat.lt_or_ge (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK (k + s + d) (k + s))).length
      (cR (k + s + d) (k + s)) with
    | inl h0 => exact h0
    | inr h0 =>
      have h1 : cR (k + s + d) (k + s) * d ^ s <=
          cR (k + s + d) (k + s) * (16 * (Ds.length + 1) * w * (k + s)) ^ s :=
        Nat.le_trans (Nat.mul_le_mul_right _ h0) hl
      have h2 : cR (k + s + d) (k + s) * (16 * (Ds.length + 1) * w * (k + s)) ^ s <
          cR (k + s + d) (k + s) * d ^ s := Nat.mul_lt_mul_of_pos_left hsmall hc
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
  obtain ⟨v, hv, ev⟩ := exists_fail _ _ hlt
  exact ⟨v, (vk_sound _ _ v hv).1, hv, lt_of_ble_false s _ ev⟩

end Found.Pnp442

#print axioms Found.Pnp442.len_blc_cnt
#print axioms Found.Pnp442.pow_mono'
#print axioms Found.Pnp442.one_le_pow
#print axioms Found.Pnp442.cnt_le
#print axioms Found.Pnp442.mem_blc
#print axioms Found.Pnp442.trues_pmask
#print axioms Found.Pnp442.len_le_pis
#print axioms Found.Pnp442.badS_selP
#print axioms Found.Pnp442.bad_count_poly
#print axioms Found.Pnp442.switchingP
#print axioms Found.Pnp442.good_seqP
