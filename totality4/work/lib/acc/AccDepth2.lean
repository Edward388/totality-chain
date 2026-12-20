/-
  lib/acc/AccDepth2.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, size bookkeeping of S2 (a)): a much
  smaller amplification depth. The folding step only needs 2N < m^(2^j); the choice j = depth (2N) (about log2 N) is
  more than needed, and j = depth2 N := depth (depth (2N)) (about log2 log2 N) suffices, with degree factor
  3^j ≤ (2 depth (2N) + 1)^2, i.e. about (log2 N)^2 instead of N^1.58.
    pow2_pow2_le    2 ≤ m → 2^(2^j) ≤ m^(2^j)
    fold_depth2     2 ≤ m → 2N < m^(2^(depth2 N))
    three_depth2    3^(depth2 N) ≤ (2 depth (2N) + 1)^2,   2^(depth (2N)) ≤ 4N + 1
    fold_auto2      the folding step with j = depth2 (norm r): no side condition left
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDNBound

namespace LibAccDepth2
open LibAccAmpDepth LibAccFoldI LibAccSeedPrefix LibAccLayerNorm LibInt LibAccMultilin LibAccPolyAmp LibAccModAmp LibAccBMod
  LibAccEvalI LibAccSubstM LibAccFoldStep

/-- the small amplification depth. -/
def depth2 (N : Nat) : Nat := depth (depth (2 * N))

theorem pow2_pow2_le {m : Nat} (hm : 2 ≤ m) : ∀ j, 2 ^ (2 ^ j) ≤ sqNat m j
  | 0 => by show 2 ^ 1 ≤ m; exact hm
  | j + 1 => by
    show 2 ^ (2 ^ j * 2) ≤ sqNat m j * sqNat m j
    have e : 2 ^ j * 2 = 2 ^ j + 2 ^ j := by generalize 2 ^ j = P; lib_nat
    rw [e, pow_add']
    exact Nat.mul_le_mul (pow2_pow2_le hm j) (pow2_pow2_le hm j)

theorem fold_depth2 {m : Nat} (hm : 2 ≤ m) (N : Nat) : 2 * N < sqNat m (depth2 N) := by
  have h1 : 2 * N < 2 ^ depth (2 * N) := depth_spec (2 * N)
  have h2 : 2 ^ depth (2 * N) ≤ 2 ^ (2 ^ depth2 N) :=
    pow_le_exp' (Nat.le_succ 1) (Nat.le_of_lt (depth_spec (depth (2 * N))))
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (pow2_pow2_le hm _))

theorem three_depth2 (N : Nat) : 3 ^ depth2 N ≤ (2 * depth (2 * N) + 1) * (2 * depth (2 * N) + 1) :=
  depth_three (depth (2 * N))

theorem two_depth (N : Nat) : 2 ^ depth (2 * N) ≤ 4 * N + 1 := by
  have e : 4 * N + 1 = 2 * (2 * N) + 1 := by lib_nat
  rw [e]; exact depth_le (2 * N)

/-- **The folding step with the small depth.** -/
theorem fold_auto2 {m : Nat} (hm : 2 ≤ m) (n : Nat) (Q : Nat → PolM)
    (h01 : ∀ x i, bmod m (evalM n x (Q i)) = 0 ∨ bmod m (evalM n x (Q i)) = 1)
    (r : List (Int × List Nat)) (h : Int → Bool) (x : Nat) :
    h (evalI r (gateV n m Q x)) = h (bmod (sqNat m (depth2 (norm r)))
      (evalM n x (substM n (fun i => ampMN n (depth2 (norm r)) (Q i)) r))) :=
  fold_step (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) n _ Q h01 r (fold_depth2 hm (norm r)) h x

end LibAccDepth2

#print axioms LibAccDepth2.pow2_pow2_le
#print axioms LibAccDepth2.fold_depth2
#print axioms LibAccDepth2.three_depth2
#print axioms LibAccDepth2.two_depth
#print axioms LibAccDepth2.fold_auto2
