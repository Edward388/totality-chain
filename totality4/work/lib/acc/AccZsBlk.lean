import lib.acc.AccZsWin
import lib.acc.AccBlockMake
import lib.acc.AccHashCnt
/-
  lib/acc/AccZsBlk.lean — T46 shared library, P vs NP cell 5' (round 399, wall W60: zero-sum blocks in the depth-3
  block format). Inputs j < n are cut into K windows of L = 10(t+1) consecutive inputs (window k = inputs Lk + i,
  i < L); the block map wb sel L K sends input j to dv L j + 1 when its window index is below K and it is selected in
  its window, else 0. colsum_win: the column sum of any form over block k is the sum over the selected window
  positions. With sel k = the zero-sum subset of AccZsWin for the window columns (zbl), every block is zero-sum in all
  t+1 coordinates mod 6 (zs_blocks) and has between 1 and L members (zs_card).
    gsum_shift, gsum_zero', dv_lt, dv_ge, wb_off, wb_in, colsum_win, ss_gsum, zz_at, card_pos, card_le, zs_blocks, zs_card
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccZsBlk
open LibMod (md dv spec md_unique)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccBlockSub (colsum)
open LibAccMod2Affine (beq_ne)
open Found.Pnp2557 (zz sh)
open Found.Pnp2558 (ss)
open LibAccZsWin (zs zs_win anyN anyN_true)

/-- window block map. -/
def wb (sel : Nat → Nat → Bool) (L K j : Nat) : Nat :=
  cond (Nat.blt (dv L j) K && sel (dv L j) (md L j)) (dv L j + 1) 0

theorem gsum_shift (f : Nat → Nat) (A : Nat) : ∀ B, gsum f (A + B) = gsum f A + gsum (fun i => f (A + i)) B
  | 0 => rfl
  | B + 1 => by
    show gsum f (A + B) + f (A + B) = gsum f A + (gsum (fun i => f (A + i)) B + f (A + B))
    rw [gsum_shift f A B, Nat.add_assoc]

theorem gsum_zero' (f : Nat → Nat) : ∀ N, (∀ i, i < N → f i = 0) → gsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show gsum f N + f N = 0
    rw [gsum_zero' f N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem dv_lt (L k j : Nat) (h : j < L * k) : dv L j < k := by
  match Nat.lt_or_ge (dv L j) k with
  | .inl l => exact l
  | .inr g =>
    have e := spec L j
    have : L * k ≤ j := by
      rw [e]; exact Nat.le_trans (Nat.mul_le_mul_left L g) (Nat.le_add_right _ _)
    exact absurd h (Nat.not_lt_of_ge this)

theorem dv_ge (L k j : Nat) (hL : 0 < L) (h : L * k + L ≤ j) : k < dv L j := by
  match Nat.lt_or_ge k (dv L j) with
  | .inl l => exact l
  | .inr g =>
    have e := spec L j
    have m := LibMod.md_lt hL j
    have : j < L * k + L := by
      rw [e]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left m _) (Nat.add_le_add_right (Nat.mul_le_mul_left L g) L)
    exact absurd h (Nat.not_le_of_gt this)

theorem wb_off (sel : Nat → Nat → Bool) (L K k j : Nat) (a : Nat → Nat) (h : dv L j ≠ k) :
    cond (Nat.beq (wb sel L K j) (k + 1)) (a j) 0 = 0 := by
  show cond (Nat.beq (cond (Nat.blt (dv L j) K && sel (dv L j) (md L j)) (dv L j + 1) 0) (k + 1)) (a j) 0 = 0
  cases Nat.blt (dv L j) K && sel (dv L j) (md L j) with
  | false => rfl
  | true =>
    show cond (Nat.beq (dv L j + 1) (k + 1)) (a j) 0 = 0
    rw [beq_ne (fun e => h (Nat.succ.inj e))]; rfl

theorem wb_in (sel : Nat → Nat → Bool) (L K k i : Nat) (a : Nat → Nat) (hi : i < L) (hk : k < K) :
    cond (Nat.beq (wb sel L K (L * k + i)) (k + 1)) (a (L * k + i)) 0 = cond (sel k i) (a (L * k + i)) 0 := by
  have u := md_unique (n := L) (a := L * k + i) (q := k) hi rfl
  show cond (Nat.beq (cond (Nat.blt (dv L (L * k + i)) K && sel (dv L (L * k + i)) (md L (L * k + i)))
    (dv L (L * k + i) + 1) 0) (k + 1)) (a (L * k + i)) 0 = _
  rw [u.1, u.2, LibAccSignQ.blt_lt hk]
  cases sel k i with
  | false => rfl
  | true => show cond (Nat.beq (k + 1) (k + 1)) _ 0 = _; rw [LibMod.beq_self]

/-- **Column sum over a window block.** -/
theorem colsum_win (sel : Nat → Nat → Bool) (L K n k : Nat) (a : Nat → Nat) (hL : 0 < L) (hk : k < K)
    (hn : L * K ≤ n) : colsum a (wb sel L K) n k = gsum (fun i => cond (sel k i) (a (L * k + i)) 0) L := by
  show gsum (fun j => cond (Nat.beq (wb sel L K j) (k + 1)) (a j) 0) n = _
  have hle : L * k + L ≤ n := Nat.le_trans (Nat.mul_le_mul_left L hk) hn
  match Nat.le.dest hle with
  | ⟨d, hd⟩ =>
    rw [← hd, LibAccHashCnt.gsum_trunc _ (L * k + L)
      (fun y hy => wb_off sel L K k y a (fun e => Nat.lt_irrefl k (e ▸ dv_ge L k y hL hy))) d,
      gsum_shift _ (L * k) L,
      gsum_zero' _ (L * k) (fun j hj => wb_off sel L K k j a (fun e => Nat.lt_irrefl k (e ▸ dv_lt L k j hj))),
      Nat.zero_add]
    exact gsum_congr _ _ L (fun i hi => wb_in sel L K k i a hi hk)

theorem ss_gsum (g : Nat → Nat → Nat) (s : Nat → Bool) (c : Nat) : ∀ n,
    ss g s n c = gsum (fun i => cond (s i) (g i c) 0) n
  | 0 => rfl
  | n + 1 => by
    show ss g s n c + cond (s n) (g n c) 0 = gsum (fun i => cond (s i) (g i c) 0) n + cond (s n) (g n c) 0
    rw [ss_gsum g s c n]

theorem zz_at : ∀ (t : Nat) (h : Nat → Nat), zz t h = 1 → ∀ c, c < t → md 6 (h c) = 0
  | 0, _, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | t + 1, h, e, c, hc => by
    have e' : cond (Nat.beq (md 6 (h 0)) 0) (zz t (sh h)) 0 = 1 := e
    cases hb : Nat.beq (md 6 (h 0)) 0 with
    | false => rw [hb] at e'; exact absurd e' (fun w => Nat.noConfusion w)
    | true =>
      rw [hb] at e'
      cases c with
      | zero => exact LibMod.beq_true hb
      | succ c => exact zz_at t (sh h) e' c (Nat.lt_of_succ_lt_succ hc)

theorem card_pos (s : Nat → Bool) : ∀ L, anyN s L = true → 0 < gsum (fun i => cond (s i) 1 0) L
  | 0, h => absurd h (fun w => Bool.noConfusion w)
  | L + 1, h => by
    show 0 < gsum (fun i => cond (s i) 1 0) L + cond (s L) 1 0
    have h' : (anyN s L || s L) = true := h
    cases hs : s L with
    | true => exact Nat.succ_pos _
    | false =>
      rw [hs] at h'
      have h'' : anyN s L = true := by cases q : anyN s L with
        | true => rfl
        | false => rw [q] at h'; exact absurd h' (fun w => Bool.noConfusion w)
      exact card_pos s L h''

theorem card_le (s : Nat → Bool) : ∀ L, gsum (fun i => cond (s i) 1 0) L ≤ L
  | 0 => Nat.le_refl 0
  | L + 1 => by
    show gsum (fun i => cond (s i) 1 0) L + cond (s L) 1 0 ≤ L + 1
    cases s L with
    | true => exact Nat.succ_le_succ (card_le s L)
    | false => exact Nat.le_succ_of_le (card_le s L)

/-- the zero-sum selector of window k. -/
def zbl (t : Nat) (G : Nat → Nat → Nat) (k : Nat) : Nat → Bool := zs t (fun i c => G (10 * (t + 1) * k + i) c)

/-- **Zero-sum blocks:** every coordinate c ≤ t has column sum 0 mod 6 over every block. -/
theorem zs_blocks (t : Nat) (G : Nat → Nat → Nat) (K n k : Nat) (hk : k < K) (hn : 10 * (t + 1) * K ≤ n)
    (c : Nat) (hc : c < t + 1) : md 6 (colsum (fun j => G j c) (wb (zbl t G) (10 * (t + 1)) K) n k) = 0 := by
  rw [colsum_win (zbl t G) (10 * (t + 1)) K n k _ (Nat.mul_pos (by decide) (Nat.succ_pos t)) hk hn,
    ← ss_gsum (fun i c => G (10 * (t + 1) * k + i) c) (zbl t G k) c]
  exact zz_at (t + 1) _ (zs_win t (fun i c => G (10 * (t + 1) * k + i) c)).1 c hc

/-- every block has between 1 and 10(t+1) members. -/
theorem zs_card (t : Nat) (G : Nat → Nat → Nat) (K n k : Nat) (hk : k < K) (hn : 10 * (t + 1) * K ≤ n) :
    0 < colsum (fun _ => 1) (wb (zbl t G) (10 * (t + 1)) K) n k ∧
    colsum (fun _ => 1) (wb (zbl t G) (10 * (t + 1)) K) n k ≤ 10 * (t + 1) := by
  rw [colsum_win (zbl t G) (10 * (t + 1)) K n k _ (Nat.mul_pos (by decide) (Nat.succ_pos t)) hk hn]
  exact ⟨card_pos _ _ (zs_win t (fun i c => G (10 * (t + 1) * k + i) c)).2, card_le _ _⟩

end LibAccZsBlk

#print axioms LibAccZsBlk.gsum_shift
#print axioms LibAccZsBlk.gsum_zero'
#print axioms LibAccZsBlk.dv_lt
#print axioms LibAccZsBlk.dv_ge
#print axioms LibAccZsBlk.wb_off
#print axioms LibAccZsBlk.wb_in
#print axioms LibAccZsBlk.colsum_win
#print axioms LibAccZsBlk.ss_gsum
#print axioms LibAccZsBlk.zz_at
#print axioms LibAccZsBlk.card_pos
#print axioms LibAccZsBlk.card_le
#print axioms LibAccZsBlk.zs_blocks
#print axioms LibAccZsBlk.zs_card
