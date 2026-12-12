/-
  T330 piece 439. found/Pnp439 -- counting the bad restrictions for a sequence of DNFs in general,
  by a union over subsequences (route W, algorithmic side: thirteenth counting piece of the
  extended switching lemma).

  On a path of the canonical tree of a sequence D_1, ..., D_m some DNFs may contribute no block
  (their canonical tree is a leaf at their turn). Dropping them (mask pmask, selection sel) keeps the
  block chains valid over the subsequence (chainS_sel: an empty block list changes neither the
  restriction nor the answers), with every remaining DNF contributing a block (neS_fz). So a vector
  bad along the sequence (BadS0: BadS without NeS) is BadS along the subsequence picked by one of the
  2^m masks, and counting through the relation to (mask, side information, code vector):
      #bad(n, k + s) <= 2^m * (cR n k * (8 w)^s)
  (bad_count_all; Impagliazzo--Matthews--Paturi 2012, Corollary 1.5 takes the same union).
    * nz, fz, sel, pmask, chainS_nil, nz_false, chainS_sel, pbs_fz, szS_sel, neS_fz, pisS_fz, allBS_fz,
      sel_mem, BL, len_bl, mem_bl, len_pmask, p2, p2_pow;
    * BadS0, badS_sel, eqBL, bad_count_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp438

namespace Found.Pnp439

open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp362 (Blocks Chain pis allB mem_app_l mem_app_r mem_app_inv)
open Found.Pnp363 (ChainL)
open Found.Pnp364 (fsts Sz)
open Found.Pnp365 (get)
open Found.Pnp366 (DistV)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_app
  len_map mem_map')
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound)
open Found.Pnp370 (PB)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl)
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp431 (chain_L)
open Found.Pnp434 (QL len_ql)
open Found.Pnp435 (PBS)
open Found.Pnp436 (SzS szS_nil)
open Found.Pnp438 (NeS BadS RelS bad_relS eqQ eqQ_eq eqQ_refl relS_inj)

/-- A block list is nonempty. -/
def nz : Blocks -> Bool
  | [] => false
  | _ :: _ => true

/-- Keep the nonempty block lists. -/
def fz : List Blocks -> List Blocks
  | [] => []
  | bs :: bss => match nz bs with
    | true => bs :: fz bss
    | false => fz bss

/-- Select by a mask; a short mask drops the rest. -/
def sel {α : Type} : List α -> List Bool -> List α
  | [], _ => []
  | _ :: _, [] => []
  | x :: l, true :: m => x :: sel l m
  | _ :: l, false :: m => sel l m

/-- The mask of the DNFs that contribute a block, one entry per DNF. -/
def pmask : List DNF -> List Blocks -> List Bool
  | [], _ => []
  | _ :: Ds, [] => false :: pmask Ds []
  | _ :: Ds, bs :: bss => nz bs :: pmask Ds bss

theorem chainS_nil : forall (Ds : List DNF) (a : Nat -> Option Bool), ChainS Ds a []
  | [], _ => True.intro
  | _ :: _, _ => True.intro

theorem nz_false : forall bs : Blocks, nz bs = false -> bs = []
  | [], _ => rfl
  | _ :: _, h => nomatch h

/-- Dropping the empty block lists keeps the chains. -/
theorem chainS_sel : forall (Ds : List DNF) (bss : List Blocks) (a : Nat -> Option Bool), ChainS Ds a bss ->
    ChainS (sel Ds (pmask Ds bss)) a (fz bss)
  | [], [], _, _ => True.intro
  | [], _ :: _, _, h => False.elim h
  | _ :: Ds, [], a, _ => by
    show ChainS (sel Ds (pmask Ds [])) a []
    exact chainS_nil _ a
  | D :: Ds, [bs], a, h => by
    have h' : ChainL D a bs := h
    cases e : nz bs with
    | true =>
      show ChainS (sel (D :: Ds) (nz bs :: pmask Ds [])) a (match nz bs with
        | true => bs :: fz []
        | false => fz [])
      rw [e]
      show ChainS (D :: sel Ds (pmask Ds [])) a [bs]
      exact h'
    | false =>
      show ChainS (sel (D :: Ds) (nz bs :: pmask Ds [])) a (match nz bs with
        | true => bs :: fz []
        | false => fz [])
      rw [e]
      exact chainS_nil _ a
  | D :: Ds, bs :: b2 :: bss, a, h => by
    have h' : Chain D a bs /\ ChainS Ds (updL a (pis bs)) (b2 :: bss) := h
    have ih := chainS_sel Ds (b2 :: bss) (updL a (pis bs)) h'.2
    cases e : nz bs with
    | true =>
      show ChainS (sel (D :: Ds) (nz bs :: pmask Ds (b2 :: bss))) a (match nz bs with
        | true => bs :: fz (b2 :: bss)
        | false => fz (b2 :: bss))
      rw [e]
      show ChainS (D :: sel Ds (pmask Ds (b2 :: bss))) a (bs :: fz (b2 :: bss))
      cases ef : fz (b2 :: bss) with
      | nil => exact chain_L bs D a h'.1
      | cons _ _ =>
        rw [ef] at ih
        exact ⟨h'.1, ih⟩
    | false =>
      show ChainS (sel (D :: Ds) (nz bs :: pmask Ds (b2 :: bss))) a (match nz bs with
        | true => bs :: fz (b2 :: bss)
        | false => fz (b2 :: bss))
      rw [e]
      have eb : bs = [] := nz_false bs e
      rw [eb] at ih
      exact ih

theorem pbs_fz : forall bss : List Blocks, PBS bss -> PBS (fz bss)
  | [], _ => True.intro
  | bs :: bss, h => by
    have h' : PB bs /\ PBS bss := h
    show PBS (match nz bs with
      | true => bs :: fz bss
      | false => fz bss)
    cases nz bs with
    | true => exact ⟨h'.1, pbs_fz bss h'.2⟩
    | false => exact pbs_fz bss h'.2

theorem szS_sel : forall (Ds : List DNF) (bss : List Blocks), SzS Ds bss -> SzS (sel Ds (pmask Ds bss)) (fz bss)
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: Ds, [], _ => szS_nil _
  | D :: Ds, bs :: bss, h => by
    have h' : Sz D bs /\ SzS Ds bss := h
    show SzS (sel (D :: Ds) (nz bs :: pmask Ds bss)) (match nz bs with
      | true => bs :: fz bss
      | false => fz bss)
    cases nz bs with
    | true => exact ⟨h'.1, szS_sel Ds bss h'.2⟩
    | false => exact szS_sel Ds bss h'.2

theorem neS_fz : forall bss : List Blocks, NeS (fz bss)
  | [] => True.intro
  | bs :: bss => by
    show NeS (match nz bs with
      | true => bs :: fz bss
      | false => fz bss)
    cases e : nz bs with
    | true =>
      refine ⟨?_, neS_fz bss⟩
      cases bs with
      | nil => cases e
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    | false => exact neS_fz bss

theorem pisS_fz : forall bss : List Blocks, pisS (fz bss) = pisS bss
  | [] => rfl
  | bs :: bss => by
    show pisS (match nz bs with
      | true => bs :: fz bss
      | false => fz bss) = pis bs ++ pisS bss
    cases e : nz bs with
    | true =>
      show pis bs ++ pisS (fz bss) = pis bs ++ pisS bss
      rw [pisS_fz bss]
    | false =>
      rw [nz_false bs e]
      exact pisS_fz bss

theorem allBS_fz : forall bss : List Blocks, allBS (fz bss) = allBS bss
  | [] => rfl
  | bs :: bss => by
    show allBS (match nz bs with
      | true => bs :: fz bss
      | false => fz bss) = allB bs ++ allBS bss
    cases e : nz bs with
    | true =>
      show allB bs ++ allBS (fz bss) = allB bs ++ allBS bss
      rw [allBS_fz bss]
    | false =>
      rw [nz_false bs e]
      exact allBS_fz bss

theorem sel_mem {α : Type} (x : α) : forall (l : List α) (m : List Bool), x ∈ sel l m -> x ∈ l
  | [], _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | y :: l, true :: m, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head l
    | inr h2 => exact List.Mem.tail y (sel_mem x l m h2)
  | y :: l, false :: m, h => List.Mem.tail y (sel_mem x l m h)

/-- All masks of length m. -/
def BL : Nat -> List (List Bool)
  | 0 => [[]]
  | m + 1 => (BL m).map (List.cons false) ++ (BL m).map (List.cons true)

def p2 : Nat -> Nat
  | 0 => 1
  | m + 1 => p2 m + p2 m

theorem len_bl : forall m : Nat, (BL m).length = p2 m
  | 0 => rfl
  | m + 1 => by
    show ((BL m).map (List.cons false) ++ (BL m).map (List.cons true)).length = p2 m + p2 m
    rw [len_app, len_map, len_map, len_bl m]

theorem mem_bl : forall l : List Bool, l ∈ BL l.length
  | [] => List.Mem.head _
  | false :: l => mem_app_l _ _ (mem_map' (List.cons false) _ l (mem_bl l))
  | true :: l => mem_app_r _ _ (mem_map' (List.cons true) _ l (mem_bl l))

theorem len_pmask : forall (Ds : List DNF) (bss : List Blocks), (pmask Ds bss).length = Ds.length
  | [], _ => rfl
  | _ :: Ds, [] => congrArg Nat.succ (len_pmask Ds [])
  | _ :: Ds, _ :: bss => congrArg Nat.succ (len_pmask Ds bss)

theorem p2_pow : forall m : Nat, p2 m = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    show p2 m + p2 m = 2 ^ m * 2
    rw [p2_pow m]
    show 2 ^ m + 2 ^ m = 2 ^ m * 1 + 2 ^ m
    rw [Nat.mul_one]

/-- Bad along a sequence, blocks not required for every DNF. -/
def BadS0 (Ds : List DNF) (n s : Nat) (v : List (Option Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get v) bss /\ PBS bss /\ SzS Ds bss /\
    DistV (allBS bss) /\ (pisS bss).length = s /\ allBS bss = fsts (pisS bss) /\
    (forall u, u ∈ allBS bss -> u < n)

theorem badS_sel (Ds : List DNF) (n s : Nat) (v : List (Option Bool)) (h : BadS0 Ds n s v) :
    Exists fun mk : List Bool => mk ∈ BL Ds.length /\ BadS (sel Ds mk) n s v := by
  obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt⟩ := h
  have hm := mem_bl (pmask Ds bss)
  rw [len_pmask] at hm
  refine ⟨pmask Ds bss, hm, fz bss, chainS_sel Ds bss (get v) hc, pbs_fz bss hp, szS_sel Ds bss hs,
    neS_fz bss, ?_, ?_, ?_, ?_⟩
  · rw [allBS_fz]; exact hd
  · rw [pisS_fz]; exact hl
  · rw [allBS_fz, pisS_fz]; exact ha
  · rw [allBS_fz]; exact hlt

/-- Equality test on masks. -/
def eqBL : List Bool -> List Bool -> Bool := eqL eqBB

/-- The counting half of the extended switching lemma for a sequence of m DNFs. -/
theorem bad_count_all (Ds : List DNF) (n k s w : Nat)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (L : List (List (Option Bool))) (hL : NodupB (eqL eqOB) L)
    (hb : forall v, v ∈ L -> v ∈ VK n (k + s) /\ BadS0 Ds n s v) :
    L.length <= 2 ^ Ds.length * (cR n k * (w * 4 * 2) ^ s) := by
  rw [← p2_pow Ds.length, ← len_bl Ds.length, ← len_vk n k, ← len_ql w s, Nat.mul_comm (VK n k).length,
    ← len_prodL (VK n k) (QL w s), ← len_prodL (prodL (VK n k) (QL w s)) (BL Ds.length)]
  refine rel_le (eqL eqOB) (eqP eqBL (eqP (eqL eqQ) (eqL eqOB)))
    (eqL_refl eqOB eqOB_refl)
    (eqP_eq eqBL _ (eqL_eq eqBB eqBB_eq) (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq)))
    (eqP_refl eqBL _ (eqL_refl eqBB eqBB_refl)
      (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl)))
    (fun v mm => mm.1 ∈ BL Ds.length /\ RelS (sel Ds mm.1) n v mm.2) L _ hL (fun v hv => ?_) ?_
  · obtain ⟨mk, hmk, hbad⟩ := badS_sel Ds n s v (hb v hv).2
    obtain ⟨m2, hm2, hR⟩ := bad_relS (sel Ds mk) n k s w (fun D hD => hw D (sel_mem D Ds mk hD)) v
      (hb v hv).1 hbad
    exact ⟨(mk, m2), mem_prodL _ m2 hm2 (BL Ds.length) mk hmk, hmk, hR⟩
  · intro a b mm ha hb' hRa hRb
    exact relS_inj (sel Ds mm.1) n a b mm.2 (vk_sound n (k + s) a (hb a ha).1).1
      (vk_sound n (k + s) b (hb b hb').1).1 hRa.2 hRb.2

end Found.Pnp439

#print axioms Found.Pnp439.chainS_nil
#print axioms Found.Pnp439.nz_false
#print axioms Found.Pnp439.chainS_sel
#print axioms Found.Pnp439.pbs_fz
#print axioms Found.Pnp439.szS_sel
#print axioms Found.Pnp439.neS_fz
#print axioms Found.Pnp439.pisS_fz
#print axioms Found.Pnp439.allBS_fz
#print axioms Found.Pnp439.sel_mem
#print axioms Found.Pnp439.len_bl
#print axioms Found.Pnp439.mem_bl
#print axioms Found.Pnp439.len_pmask
#print axioms Found.Pnp439.p2_pow
#print axioms Found.Pnp439.badS_sel
#print axioms Found.Pnp439.bad_count_all
