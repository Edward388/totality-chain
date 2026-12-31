/-
  lib/acc/AccPairCount2.lean — T46 shared library, P vs NP cell 5' (round 733). **Pair counting without the diagonal
  loss.** If every pair of distinct b, c < k lies in a common set T g (g < r), then
  k * k + sum_g t_g <= k + sum_g t_g * t_g (pair_count2), t_g = |T g|: the diagonal cells give back sum_g t_g. With
  t_g <= s this is k * k + W <= k + s * W, i.e. k (k - 1) <= (s - 1) W (pair_count2F). For the MOD_2-top count-gate
  circuits of AccPairCoverF with fan-in at most 5: n (n - 1) <= 4 W (wires_fanin2), matched exactly by the
  projective-plane circuits (21 points, PG(2,4): W = 105 = 21 * 20 / 4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairCoverF
namespace LibAccPairCount2
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairCount (sum_diag0 one_le_pair sq_sum)
open LibAccSubXorTop (xsF b2f)
open LibAccSubXor (cntB)
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz sz_gsum)

theorem ind_self (p : Bool) : ind (p && p) = ind p := by cases p <;> rfl

theorem sum_diag1 (b : Nat) : ∀ m, b < m → gsum (fun c => ind (Nat.beq b c)) m = 1
  | 0, h => absurd h (Nat.not_lt_zero b)
  | m + 1, h => by
    show gsum (fun c => ind (Nat.beq b c)) m + ind (Nat.beq b m) = 1
    cases q : Nat.beq b m
    · have hb : b < m := by
        cases Nat.lt_or_ge b m with
        | inl l => exact l
        | inr g =>
          have e : b = m := Nat.le_antisymm (Nat.le_of_lt_succ h) g
          rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q
      rw [sum_diag1 b m hb]; rfl
    · have e : b = m := LibMod.beq_true q
      rw [sum_diag0 b m (Nat.le_of_eq e.symm)]; rfl

theorem cell (k r : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true) (b c : Nat) (hb : b < k) (hc : c < k) :
    1 + ind (Nat.beq b c) * gsum (fun g => ind (T g b)) r
      ≤ ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · have p := one_le_pair k r T h b c hb hc
    rw [q] at p
    show 1 + 0 * gsum (fun g => ind (T g b)) r ≤ 0 + gsum (fun g => ind (T g b && T g c)) r
    rw [Nat.zero_mul, Nat.add_zero]; exact p
  · have e : b = c := LibMod.beq_true q
    rw [← e]
    show 1 + 1 * gsum (fun g => ind (T g b)) r ≤ 1 + gsum (fun g => ind (T g b && T g b)) r
    rw [Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_of_eq (gsum_congr _ _ r (fun g _ => (ind_self (T g b)).symm))) 1

theorem row (k : Nat) (X : Nat) (b : Nat) (hb : b < k) :
    gsum (fun c => 1 + ind (Nat.beq b c) * X) k = k + X := by
  rw [LibAccHashSum.gsum_add, gsum_const]
  have e : gsum (fun c => ind (Nat.beq b c) * X) k = X := by
    have e2 : gsum (fun c => ind (Nat.beq b c) * X) k = gsum (fun c => X * ind (Nat.beq b c)) k :=
      gsum_congr _ _ k (fun c _ => Nat.mul_comm _ _)
    rw [e2, gsum_mul, sum_diag1 b k hb, Nat.mul_one]
  rw [e, Nat.mul_one]

/-- **Pair counting without the diagonal loss.** -/
theorem pair_count2 (k r : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true) :
    k * k + gsum (fun g => gsum (fun b => ind (T g b)) k) r
      ≤ k + gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
  have s1 : gsum (fun b => gsum (fun c => 1 + ind (Nat.beq b c) * gsum (fun g => ind (T g b)) r) k) k ≤
      gsum (fun b => gsum (fun c => ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => cell k r T h b c hb hc))
  have l1 : gsum (fun b => gsum (fun c => 1 + ind (Nat.beq b c) * gsum (fun g => ind (T g b)) r) k) k
      = gsum (fun b => k + gsum (fun g => ind (T g b)) r) k :=
    gsum_congr _ _ k (fun b hb => row k _ b hb)
  have l2 : gsum (fun b => k + gsum (fun g => ind (T g b)) r) k
      = k * k + gsum (fun g => gsum (fun b => ind (T g b)) k) r := by
    rw [LibAccHashSum.gsum_add, gsum_const, gsum_swap (fun b g => ind (T g b)) r k]
  have r1 : gsum (fun b => gsum (fun c => ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k := by
    rw [← LibAccHashSum.gsum_add]
    apply gsum_congr
    intro b _
    exact LibAccHashSum.gsum_add _ _ k
  have r2 : gsum (fun b => gsum (fun c => ind (Nat.beq b c)) k) k = k := by
    rw [gsum_congr _ (fun _ => 1) k (fun b hb => sum_diag1 b k hb), gsum_const, Nat.mul_one]
  have r3 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => ind (T g b && T g c)) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => ind (T g b && T g c)) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => ind (T g b && T g c)) k) r k]
    apply gsum_congr
    intro g _
    exact sq_sum k (T g)
  rw [l1, l2] at s1
  rw [r1, r2, r3] at s1
  exact s1

theorem pair_count2F (k r s : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true)
    (hs : ∀ g, g < r → gsum (fun b => ind (T g b)) k ≤ s) :
    k * k + gsum (fun g => gsum (fun b => ind (T g b)) k) r
      ≤ k + s * gsum (fun g => gsum (fun b => ind (T g b)) k) r := by
  refine Nat.le_trans (pair_count2 k r T h) (Nat.add_le_add_left ?_ k)
  rw [← gsum_mul]
  exact gsum_le _ _ r (fun g hg => Nat.mul_le_mul_right _ (hs g hg))

/-- **Fan-in at most s: n * n + W <= n + s * W, so n (n - 1) <= (s - 1) W.** -/
theorem wires_fanin2 (n r s : Nat) (S : Nat → Nat → Bool) (F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (hs : ∀ g, g < r → sz (S g) n ≤ s) :
    n * n + gsum (fun g => sz (S g) n) r ≤ n + s * gsum (fun g => sz (S g) n) r := by
  have w := pair_count2F n r s (fun g b => S g b)
    (fun b c hb hc hbc => LibAccPairCoverF.pair_coverF n r S F hC b c hb hc hbc)
    (fun g hg => by rw [sz_gsum]; exact hs g hg)
  rw [gsum_congr (fun g => gsum (fun b => ind (S g b)) n) (fun g => sz (S g) n) r (fun g _ => sz_gsum (S g) n)] at w
  exact w

end LibAccPairCount2

#print axioms LibAccPairCount2.ind_self
#print axioms LibAccPairCount2.sum_diag1
#print axioms LibAccPairCount2.cell
#print axioms LibAccPairCount2.row
#print axioms LibAccPairCount2.pair_count2
#print axioms LibAccPairCount2.pair_count2F
#print axioms LibAccPairCount2.wires_fanin2
