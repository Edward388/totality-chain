import lib.acc.AccZsBlk
/-
  lib/acc/AccZsMerge.lean — T46 shared library, P vs NP cell 5' (round 401, wall W60: merging zero-sum blocks).
  Given a block map bw (values 0..K) and a class E of block indices, the merged map mg bw E c K sends an input in
  block k to the group blk E c K k of AccBlockMake (consecutive runs of c blocks of class E). mg_colsum: the column
  sum of a form over a merged block is the sum of the column sums of its member blocks. Hence zero-sum blocks stay
  zero-sum (mg_zero), a form nonzero on one block only stays nonzero on one merged block only (mg_single), and when
  every class-E block has size w mod q, every merged block has size c w mod q (mg_size).
    gsum_cond, md_gsum0, mg_pt, mg_colsum, mg_le, mg_zero, mg_single, mg_size
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccZsMerge
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccBlockSub (colsum)
open LibAccBlockMake (grp blk blk_le blk_mem colsum_one sum_const)
open LibAccHashSum (gsum_swap gsum_pt)
open LibAccZsBlk (gsum_zero')

/-- merged block map. -/
def mg (bw : Nat → Nat) (E : Nat → Bool) (c K j : Nat) : Nat :=
  cond (Nat.beq (bw j) 0) 0 (blk E c K (Nat.pred (bw j)))

theorem gsum_cond (b : Bool) (f : Nat → Nat) (n : Nat) : gsum (fun j => cond b (f j) 0) n = cond b (gsum f n) 0 := by
  cases b with
  | true => rfl
  | false => exact gsum_zero' _ n (fun _ _ => rfl)

theorem md_gsum0 (m : Nat) (hm : 0 < m) (f : Nat → Nat) : ∀ N, (∀ k, k < N → md m (f k) = 0) → md m (gsum f N) = 0
  | 0, _ => LibMod.md_of_lt hm hm
  | N + 1, h => by
    show md m (gsum f N + f N) = 0
    rw [LibMod.md_add hm, md_gsum0 m hm f N (fun k hk => h k (Nat.lt_succ_of_lt hk)), h N (Nat.lt_succ_self N)]
    exact LibMod.md_of_lt hm hm

theorem mg_pt (bw : Nat → Nat) (E : Nat → Bool) (c K k' j : Nat) (a : Nat → Nat) (hle : bw j ≤ K) :
    cond (Nat.beq (mg bw E c K j) (k' + 1)) (a j) 0
      = gsum (fun k => cond (Nat.beq (blk E c K k) (k' + 1)) (cond (Nat.beq (bw j) (k + 1)) (a j) 0) 0) K := by
  show cond (Nat.beq (cond (Nat.beq (bw j) 0) 0 (blk E c K (Nat.pred (bw j)))) (k' + 1)) (a j) 0
      = gsum (fun k => cond (Nat.beq (blk E c K k) (k' + 1)) (cond (Nat.beq (bw j) (k + 1)) (a j) 0) 0) K
  revert hle
  cases bw j with
  | zero =>
    intro _
    show (0 : Nat) = _
    exact (gsum_zero' _ K (fun k _ => by
      show cond (Nat.beq (blk E c K k) (k' + 1)) 0 0 = 0
      cases Nat.beq (blk E c K k) (k' + 1) <;> rfl)).symm
  | succ b =>
    intro hle
    show cond (Nat.beq (blk E c K b) (k' + 1)) (a j) 0 = _
    rw [gsum_congr _ (fun k => cond (Nat.beq b k) (cond (Nat.beq (blk E c K k) (k' + 1)) (a j) 0) 0) K (fun k _ => by
      show cond (Nat.beq (blk E c K k) (k' + 1)) (cond (Nat.beq b k) (a j) 0) 0
        = cond (Nat.beq b k) (cond (Nat.beq (blk E c K k) (k' + 1)) (a j) 0) 0
      cases Nat.beq b k <;> cases Nat.beq (blk E c K k) (k' + 1) <;> rfl)]
    exact (gsum_pt (fun k => cond (Nat.beq (blk E c K k) (k' + 1)) (a j) 0) b K hle).symm

/-- **Column sums over merged blocks.** -/
theorem mg_colsum (bw : Nat → Nat) (E : Nat → Bool) (c K n k' : Nat) (a : Nat → Nat) (hbw : ∀ j, j < n → bw j ≤ K) :
    colsum a (mg bw E c K) n k' = gsum (fun k => cond (Nat.beq (blk E c K k) (k' + 1)) (colsum a bw n k) 0) K := by
  show gsum (fun j => cond (Nat.beq (mg bw E c K j) (k' + 1)) (a j) 0) n = _
  rw [gsum_congr _ _ n (fun j hj => mg_pt bw E c K k' j a (hbw j hj)),
    gsum_swap (fun j k => cond (Nat.beq (blk E c K k) (k' + 1)) (cond (Nat.beq (bw j) (k + 1)) (a j) 0) 0) K n]
  exact gsum_congr _ _ K (fun k _ => gsum_cond _ _ n)

theorem mg_le (bw : Nat → Nat) (E : Nat → Bool) (c K j : Nat) : mg bw E c K j ≤ (grp E c K).1 := by
  show cond (Nat.beq (bw j) 0) 0 (blk E c K (Nat.pred (bw j))) ≤ _
  cases Nat.beq (bw j) 0 with
  | true => exact Nat.zero_le _
  | false => exact blk_le E c K _

theorem mg_zero (bw : Nat → Nat) (E : Nat → Bool) (c K n k' : Nat) (a : Nat → Nat) (hbw : ∀ j, j < n → bw j ≤ K)
    (h : ∀ k, k < K → md 6 (colsum a bw n k) = 0) : md 6 (colsum a (mg bw E c K) n k') = 0 := by
  rw [mg_colsum bw E c K n k' a hbw]
  exact md_gsum0 6 (by decide) _ K (fun k hk => by
    cases Nat.beq (blk E c K k) (k' + 1) with
    | true => exact h k hk
    | false => rfl)

theorem mg_single (bw : Nat → Nat) (E : Nat → Bool) (c K n k' k0 : Nat) (a : Nat → Nat) (hbw : ∀ j, j < n → bw j ≤ K)
    (h : ∀ k, k < K → k ≠ k0 → md 6 (colsum a bw n k) = 0) (hk : Nat.beq (blk E c K k0) (k' + 1) = false) :
    md 6 (colsum a (mg bw E c K) n k') = 0 := by
  rw [mg_colsum bw E c K n k' a hbw]
  exact md_gsum0 6 (by decide) _ K (fun k hkK => by
    match Nat.decEq k k0 with
    | isTrue e => show md 6 (cond (Nat.beq (blk E c K k) (k' + 1)) _ 0) = 0; rw [e, hk]; rfl
    | isFalse ne =>
      cases Nat.beq (blk E c K k) (k' + 1) with
      | true => exact h k hkK ne
      | false => rfl)

theorem mg_size (q : Nat) (hq : 0 < q) (bw : Nat → Nat) (E : Nat → Bool) (c K n k' w : Nat) (hc : 0 < c)
    (hbw : ∀ j, j < n → bw j ≤ K) (hk : k' < (grp E c K).1)
    (hw : ∀ k, k < K → E k = true → md q (colsum (fun _ => 1) bw n k) = md q w) :
    md q (colsum (fun _ => 1) (mg bw E c K) n k') = md q (c * w) := by
  rw [mg_colsum bw E c K n k' _ hbw,
    sum_const q hq (fun k => Nat.beq (blk E c K k) (k' + 1)) (fun k => colsum (fun _ => 1) bw n k) w K
      (fun k hkK hP => hw k hkK (blk_mem E c K k k' hP))]
  have e : gsum (fun k => cond (Nat.beq (blk E c K k) (k' + 1)) 1 0) K = c := colsum_one E c K k' hc hk
  rw [e]

end LibAccZsMerge

#print axioms LibAccZsMerge.gsum_cond
#print axioms LibAccZsMerge.md_gsum0
#print axioms LibAccZsMerge.mg_pt
#print axioms LibAccZsMerge.mg_colsum
#print axioms LibAccZsMerge.mg_le
#print axioms LibAccZsMerge.mg_zero
#print axioms LibAccZsMerge.mg_single
#print axioms LibAccZsMerge.mg_size
