/-
  lib/acc/AccBlkSum.lean — T46 shared library, P vs NP cell 5' (round 1269, ladder J6 preparation).
  Sums over K M indices cut into M blocks of K (sum_blocks), block position and block number of K C + p
  (blk_md, blk_dv), and Chinese remainders for 6 = 2 * 3 (crt6) and 12 = 3 * 4 (crt12).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccListFun
namespace LibAccBlkSum
open LibMod (md dv md_lt md_unique md_add_mul)
open LibAccCoverB (sumN)

theorem sum_shift (f : Nat → Nat) (a : Nat) : ∀ b : Nat, sumN f (a + b) = sumN f a + sumN (fun p => f (a + p)) b
  | 0 => rfl
  | b + 1 => by
    show sumN f (a + b) + f (a + b) = sumN f a + (sumN (fun p => f (a + p)) b + f (a + b))
    rw [sum_shift f a b]; lib_nat

/-- **sum_blocks.** A sum over M K indices, cut into M blocks of K consecutive indices. -/
theorem sum_blocks (f : Nat → Nat) (K : Nat) : ∀ M : Nat,
    sumN f (K * M) = sumN (fun C => sumN (fun p => f (K * C + p)) K) M
  | 0 => rfl
  | M + 1 => by
    show sumN f (K * M + K) = sumN (fun C => sumN (fun p => f (K * C + p)) K) M + sumN (fun p => f (K * M + p)) K
    rw [sum_shift f (K * M) K, sum_blocks f K M]

theorem blk_md (K C p : Nat) (hp : p < K) : md K (K * C + p) = p := (md_unique hp rfl).1
theorem blk_dv (K C p : Nat) (hp : p < K) : dv K (K * C + p) = C := (md_unique hp rfl).2

theorem six_pos : 0 < 6 := Nat.zero_lt_succ 5
theorem twelve_pos : 0 < 12 := Nat.zero_lt_succ 11

theorem md_split (n k x : Nat) (hn : 0 < n) : md n x = md n (md (n * k) x) := by
  have e := LibMod.spec (n * k) x
  have h : md n x = md n (md (n * k) x + n * (k * dv (n * k) x)) := by
    rw [show md (n * k) x + n * (k * dv (n * k) x) = x by
      generalize md (n * k) x = r at e; generalize dv (n * k) x = q at e; rw [e]; lib_nat]
  rw [h, md_add_mul hn]

/-- Chinese remainders for 6 = 2 * 3. -/
theorem crt6 (x : Nat) (h2 : md 2 x = 0) (h3 : md 3 x = 0) : md 6 x = 0 := by
  rw [md_split 2 3 x (Nat.zero_lt_succ 1)] at h2
  rw [md_split 3 2 x (Nat.zero_lt_succ 2)] at h3
  have hl := md_lt six_pos x
  generalize md 6 x = r at *
  match r, hl, h2, h3 with
  | 0, _, _, _ => rfl
  | 1, _, h, _ => exact absurd h (by decide)
  | 2, _, _, h => exact absurd h (by decide)
  | 3, _, h, _ => exact absurd h (by decide)
  | 4, _, _, h => exact absurd h (by decide)
  | 5, _, h, _ => exact absurd h (by decide)
  | k + 6, hl, _, _ => exact absurd (Nat.lt_of_add_lt_add_right (show k + 6 < 0 + 6 from hl)) (Nat.not_lt_zero k)

/-- Chinese remainders for 12 = 3 * 4. -/
theorem crt12 (x : Nat) (h3 : md 3 x = 0) (h4 : md 4 x = 2) : md 12 x = 6 := by
  rw [md_split 3 4 x (Nat.zero_lt_succ 2)] at h3
  rw [md_split 4 3 x (Nat.zero_lt_succ 3)] at h4
  have hl := md_lt twelve_pos x
  generalize md 12 x = r at *
  match r, hl, h3, h4 with
  | 0, _, _, h => exact absurd h (by decide)
  | 1, _, h, _ => exact absurd h (by decide)
  | 2, _, h, _ => exact absurd h (by decide)
  | 3, _, _, h => exact absurd h (by decide)
  | 4, _, h, _ => exact absurd h (by decide)
  | 5, _, h, _ => exact absurd h (by decide)
  | 6, _, _, _ => rfl
  | 7, _, h, _ => exact absurd h (by decide)
  | 8, _, h, _ => exact absurd h (by decide)
  | 9, _, _, h => exact absurd h (by decide)
  | 10, _, h, _ => exact absurd h (by decide)
  | 11, _, h, _ => exact absurd h (by decide)
  | k + 12, hl, _, _ => exact absurd (Nat.lt_of_add_lt_add_right (show k + 12 < 0 + 12 from hl)) (Nat.not_lt_zero k)

end LibAccBlkSum

#print axioms LibAccBlkSum.sum_shift
#print axioms LibAccBlkSum.sum_blocks
#print axioms LibAccBlkSum.blk_md
#print axioms LibAccBlkSum.blk_dv
#print axioms LibAccBlkSum.six_pos
#print axioms LibAccBlkSum.twelve_pos
#print axioms LibAccBlkSum.md_split
#print axioms LibAccBlkSum.crt6
#print axioms LibAccBlkSum.crt12
