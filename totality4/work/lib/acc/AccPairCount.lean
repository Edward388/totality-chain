/-
  lib/acc/AccPairCount.lean — T46 shared library, P vs NP cell 5' (round 474, wall W62a: counting block pairs).
  If every pair of distinct blocks b, c < k is touched together by some gate g < r (T g b, T g c), then
  k * k <= k + sum_g t_g * t_g with t_g the number of blocks gate g touches (pair_count). With pair_touch
  (AccPairTouch) this gives the depth-2 MOD_6 bound for the blockwise inner products: dep2_pairs, and with every
  t_g <= F, k * k <= k + F * sum_g t_g (pair_countF).
    ind_and, sum_diag0, sum_diag, one_le_pair, sq_sum, pair_count, pair_countF, dep2_pairs
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairTouch
import lib.acc.AccHashAvg
import lib.acc.AccIndep
namespace LibAccPairCount
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccIndep (gsum_pos)
open LibAccRowSig (C2)
open LibAccPairTouch (emb tch ipB pair_touch)

theorem ind_and (p q : Bool) : ind (p && q) = ind p * ind q := by
  cases p <;> cases q <;> rfl

theorem sum_diag0 (b : Nat) : ∀ m, m ≤ b → gsum (fun c => ind (Nat.beq b c)) m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show gsum (fun c => ind (Nat.beq b c)) m + ind (Nat.beq b m) = 0
    rw [sum_diag0 b m (Nat.le_of_succ_le h), LibAccMod2Affine.beq_ne (Nat.ne_of_gt (Nat.lt_of_succ_le h))]
    rfl

theorem sum_diag (b : Nat) : ∀ m, gsum (fun c => ind (Nat.beq b c)) m ≤ 1
  | 0 => Nat.zero_le 1
  | m + 1 => by
    show gsum (fun c => ind (Nat.beq b c)) m + ind (Nat.beq b m) ≤ 1
    cases q : Nat.beq b m
    · exact sum_diag b m
    · have e : b = m := LibMod.beq_true q
      rw [sum_diag0 b m (Nat.le_of_eq e.symm)]
      exact Nat.le_refl 1

theorem one_le_pair (k r : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true) (b c : Nat) (hb : b < k) (hc : c < k) :
    1 ≤ ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · obtain ⟨g, hg, h1, h2⟩ := h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q)
    have p := gsum_pos (fun g => ind (T g b && T g c)) g r hg
    have v : ind (T g b && T g c) = 1 := by rw [h1, h2]; rfl
    rw [v] at p
    exact Nat.le_trans p (Nat.le_add_left _ _)
  · exact Nat.le_add_right 1 _

theorem sq_sum (k : Nat) (t : Nat → Bool) :
    gsum (fun b => gsum (fun c => ind (t b && t c)) k) k
      = gsum (fun b => ind (t b)) k * gsum (fun b => ind (t b)) k := by
  have e1 : gsum (fun b => gsum (fun c => ind (t b && t c)) k) k
      = gsum (fun b => gsum (fun c => ind (t c)) k * ind (t b)) k := by
    apply gsum_congr
    intro b _
    rw [Nat.mul_comm, ← gsum_mul]
    apply gsum_congr
    intro c _
    exact ind_and (t b) (t c)
  rw [e1, Nat.mul_comm, ← gsum_mul]

/-- **Pair counting.** -/
theorem pair_count (k r : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
  have s1 : gsum (fun _ => gsum (fun _ => 1) k) k ≤
      gsum (fun b => gsum (fun c => ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pair k r T h b c hb hc))
  have c1 : gsum (fun _ => gsum (fun _ => 1) k) k = k * k := by
    rw [gsum_const 1 k]
    show gsum (fun _ => k * 1) k = k * k
    rw [gsum_const, Nat.mul_one]
  have s2 : gsum (fun b => gsum (fun c => ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k := by
    rw [← LibAccHashSum.gsum_add]
    apply gsum_congr
    intro b _
    exact LibAccHashSum.gsum_add _ _ k
  have s3 : gsum (fun b => gsum (fun c => ind (Nat.beq b c)) k) k ≤ k := by
    have w := gsum_le (fun b => gsum (fun c => ind (Nat.beq b c)) k) (fun _ => 1) k (fun b _ => sum_diag b k)
    rw [gsum_const, Nat.mul_one] at w
    exact w
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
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
  rw [c1, s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

theorem pair_countF (k r F : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → ∃ g, g < r ∧ T g b = true ∧ T g c = true)
    (hF : ∀ g, g < r → gsum (fun b => ind (T g b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun g => gsum (fun b => ind (T g b)) k) r := by
  have p := pair_count k r T h
  rw [← gsum_mul]
  exact Nat.le_trans p (Nat.add_le_add_left (gsum_le _ _ r (fun g hg => Nat.mul_le_mul_right _ (hF g hg))) k)

/-- **Depth-2 MOD_6 circuits computing all blockwise inner products.** If for every two distinct blocks b, c < k
the circuit computes the inner product of blocks b and c (others zero), then k*k <= k + sum_g t_g^2, t_g the number
of blocks on which gate g has a nonzero weight mod 6. -/
theorem dep2_pairs (n r k : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hc : ∀ b c, b < k → c < k → b ≠ c → ∀ y z : Nat → Bool, C2 n r a h T (emb b c y z) = ipB y z 6) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (tch (a g) b)) k * gsum (fun b => ind (tch (a g) b)) k) r :=
  pair_count k r (fun g b => tch (a g) b) (fun b c hb hcc hne => pair_touch n r a h T b c (hc b c hb hcc hne))

end LibAccPairCount

#print axioms LibAccPairCount.ind_and
#print axioms LibAccPairCount.sum_diag0
#print axioms LibAccPairCount.sum_diag
#print axioms LibAccPairCount.one_le_pair
#print axioms LibAccPairCount.sq_sum
#print axioms LibAccPairCount.pair_count
#print axioms LibAccPairCount.pair_countF
#print axioms LibAccPairCount.dep2_pairs
