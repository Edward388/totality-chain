/-
  lib/acc/AccPairSum.lean — T46 shared library, P vs NP cell 5' (round 561). Pair-cover counting for XOR-of-MOD_3
  circuits (0/1 weights) computing the second count bit b2, with no hypothesis on the gates: n^2 <= n + sum of the
  squared support sizes (pair_sum); if every support has at most s inputs then n^2 <= n + r s^2 (gates_small, so
  supports of size <= 3 force r >= (n^2 - n)/9); in general n^2 <= n + r s^2 + B n^2 where B is the number of gates
  with more than s inputs (gates_split).
    gsum_add2, ble_false, cnt_le, pair_sum, gates_small, gates_split
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRestrict0
namespace LibAccPairSum
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccMod3Gates (sz sz_gsum)

theorem gsum_add2 (a b : Nat → Nat) : ∀ N, gsum (fun g => a g + b g) N = gsum a N + gsum b N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun g => a g + b g) N + (a N + b N) = (gsum a N + a N) + (gsum b N + b N)
    rw [gsum_add2 a b N, Nat.add_add_add_comm]

theorem ble_false : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false a b h)

theorem cnt_le (P y : Nat → Bool) : ∀ n, cntS P y n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 ≤ n + 1
    cases P n && y n
    · exact Nat.le_succ_of_le (cnt_le P y n)
    · exact Nat.succ_le_succ (cnt_le P y n)

/-- **Pair cover, summed.** -/
theorem pair_sum (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n)) :
    n * n ≤ n + gsum (fun g => sz (S g) n * sz (S g) n) r := by
  have pc := LibAccPairCount.pair_count n r (fun g b => S g b) (fun b c hb hc hbc => by
    obtain ⟨g, hg, h1, h2⟩ := LibAccPairCover3.pair_cover n r S t hC b c hb hc hbc
    exact ⟨g, hg, h1, h2⟩)
  refine Nat.le_trans pc (Nat.add_le_add_left (LibAccHashAvg.gsum_le _ _ r (fun g _ => ?_)) n)
  show gsum (fun b => ind (S g b)) n * gsum (fun b => ind (S g b)) n ≤ sz (S g) n * sz (S g) n
  rw [sz_gsum]
  exact Nat.le_refl _

/-- **Small supports force quadratically many gates.** -/
theorem gates_small (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hs : ∀ g, g < r → sz (S g) n ≤ s) :
    n * n ≤ n + r * (s * s) := by
  refine Nat.le_trans (pair_sum n r S t hC) (Nat.add_le_add_left ?_ n)
  refine Nat.le_trans (LibAccHashAvg.gsum_le _ (fun _ => s * s) r (fun g hg => Nat.mul_le_mul (hs g hg) (hs g hg)))
    (Nat.le_of_eq (LibAccHashCnt.gsum_const _ r))

/-- **Two-branch count: few large gates or many gates.** -/
theorem gates_split (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n)) :
    n * n ≤ n + (r * (s * s) + n * n * gsum (fun g => ind (Nat.ble (s + 1) (sz (S g) n))) r) := by
  refine Nat.le_trans (pair_sum n r S t hC) (Nat.add_le_add_left ?_ n)
  have term : ∀ g, g < r → sz (S g) n * sz (S g) n ≤ s * s + n * n * ind (Nat.ble (s + 1) (sz (S g) n)) := by
    intro g _
    have hle : sz (S g) n ≤ n := cnt_le (S g) (fun _ => true) n
    cases e : Nat.ble (s + 1) (sz (S g) n)
    · have l : sz (S g) n ≤ s := Nat.le_of_lt_succ (ble_false _ _ e)
      show sz (S g) n * sz (S g) n ≤ s * s + n * n * 0
      rw [Nat.mul_zero, Nat.add_zero]
      exact Nat.mul_le_mul l l
    · show sz (S g) n * sz (S g) n ≤ s * s + n * n * 1
      rw [Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul hle hle) (Nat.le_add_left _ _)
  refine Nat.le_trans (LibAccHashAvg.gsum_le _ _ r term) ?_
  rw [gsum_add2, LibAccHashCnt.gsum_const, LibAccHashAvg.gsum_mul]
  exact Nat.le_refl _

end LibAccPairSum

#print axioms LibAccPairSum.gsum_add2
#print axioms LibAccPairSum.ble_false
#print axioms LibAccPairSum.cnt_le
#print axioms LibAccPairSum.pair_sum
#print axioms LibAccPairSum.gates_small
#print axioms LibAccPairSum.gates_split
