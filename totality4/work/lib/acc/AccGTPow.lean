/-
  lib/acc/AccGTPow.lean — T46 shared library, P vs NP cell 5' (round 1643, MixLB route (e1), step 1): multinomial
  expansion by base-n digits. For u : Nat -> Nat, (Σ_{j<n} u j)^e = Σ_{i<n^e} Π_{q<e} u (digit q of i in base n)
  (pow_expand), where the product is prodD u n i e = u (i mod n) * prodD u n (i div n) (e - 1). The tuple of e
  indices of a term of the expansion is thus read off from the index i itself (no choice). Used to turn the Fermat
  polynomial 1 - v^(p-1) of a top MOD_p gate (Grolmusz–Tardos Lemma 3.1–3.2, SIAM J. Comput. 29 (2000), p. 1213)
  into a mod-p sum of products of at most p - 1 bottom gates. Sums, block splitting and right multiplication are
  those of AccCoverB, AccBlkSum and AccZs4Q. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkSum
import lib.acc.AccZs4Q

namespace LibAccGTPow
open LibMod
open LibAccCoverB (sumN sum_congr)
open LibAccBlkSum (sum_blocks blk_md blk_dv)
open LibAccZs4Q (sum_mulr)

/-- Π of u over the first e base-n digits of i. -/
def prodD (u : Nat → Nat) (n : Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => u (md n i) * prodD u n (dv n i) e

theorem mul_sum (f : Nat → Nat) (c : Nat) : ∀ M, c * sumN f M = sumN (fun i => c * f i) M
  | 0 => Nat.mul_zero c
  | M + 1 => by
    show c * (sumN f M + f M) = sumN (fun i => c * f i) M + c * f M
    rw [← mul_sum f c M]
    generalize sumN f M = s
    generalize f M = y
    lib_nat

/-- the digits of n i + j. -/
theorem prodD_step (u : Nat → Nat) (n i j e : Nat) (hj : j < n) :
    prodD u n (n * i + j) (e + 1) = u j * prodD u n i e := by
  show u (md n (n * i + j)) * prodD u n (dv n (n * i + j)) e = u j * prodD u n i e
  rw [blk_md n i j hj, blk_dv n i j hj]

/-- **multinomial expansion by digits.** -/
theorem pow_expand (u : Nat → Nat) (n : Nat) : ∀ e, sumN u n ^ e = sumN (fun i => prodD u n i e) (n ^ e)
  | 0 => rfl
  | e + 1 => by
    show sumN u n ^ e * sumN u n = sumN (fun i => prodD u n i (e + 1)) (n ^ e * n)
    rw [pow_expand u n e, Nat.mul_comm (n ^ e) n, sum_blocks, sum_mulr]
    refine sum_congr _ _ (n ^ e) (fun i _ => ?_)
    show prodD u n i e * sumN u n = sumN (fun j => prodD u n (n * i + j) (e + 1)) n
    rw [mul_sum]
    exact sum_congr _ _ n (fun j hj => by rw [prodD_step u n i j e hj]; exact Nat.mul_comm _ _)

end LibAccGTPow

#print axioms LibAccGTPow.mul_sum
#print axioms LibAccGTPow.prodD_step
#print axioms LibAccGTPow.pow_expand
