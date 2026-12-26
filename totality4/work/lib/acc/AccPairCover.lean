/-
  lib/acc/AccPairCover.lean — T46 shared library, P vs NP cell 5' (round 845). **Covering all pairs of an s-set by
  sets that each meet it in at most c points.** With pX Q s the number of pairs j' < j < s inside Q and cX Q s its size,
  2 pX + cX = cX^2 (pX_exact). If K sets H_k (k < K), each with at most c points below s, contain every pair
  i < j < s, then s * s + K * c <= s + K * (c * c) (pair_cover), i.e. K >= s (s - 1) / (c (c - 1)). Used in round 844
  for the third gates forced by the pair cap. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2W3Upper
import lib.acc.AccWiresMixed
namespace LibAccPairCover
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (cX pX gsum_le gsum_zero)
open LibAccHashSum (gsum_swap gsum_add)
open LibAccZsList (le_cancel_l)

theorem inner (Q : Nat → Bool) (n : Nat) : gsum (fun j' => ind (Q j' && Q n)) n = ind (Q n) * cX Q n := by
  cases hq : Q n
  · show _ = 0 * cX Q n
    rw [Nat.zero_mul]
    have e : gsum (fun j' => ind (Q j' && false)) n = gsum (fun _ => 0) n :=
      gsum_congr _ _ n (fun j' _ => by cases Q j' <;> rfl)
    rw [e, gsum_zero]
  · show _ = 1 * cX Q n
    rw [Nat.one_mul]
    exact gsum_congr _ _ n (fun j' _ => by cases Q j' <;> rfl)

theorem ind_sq (b : Bool) : ind b * ind b = ind b := by cases b <;> rfl

theorem pX_exact (Q : Nat → Bool) : ∀ n, 2 * pX Q n + cX Q n = cX Q n * cX Q n
  | 0 => rfl
  | n + 1 => by
    show 2 * (pX Q n + gsum (fun j' => ind (Q j' && Q n)) n) + (cX Q n + ind (Q n))
      = (cX Q n + ind (Q n)) * (cX Q n + ind (Q n))
    rw [inner]
    have ih := pX_exact Q n
    have hs := ind_sq (Q n)
    generalize pX Q n = p at ih ⊢
    generalize cX Q n = x at ih ⊢
    generalize ind (Q n) = q at hs ⊢
    have e1 : 2 * (p + q * x) + (x + q) = (2 * p + x) + 2 * q * x + q := by lib_nat
    have e2 : (x + q) * (x + q) = x * x + 2 * q * x + q * q := by lib_nat
    rw [e1, e2, ih, hs]

theorem sq_mono (x c : Nat) (h : x ≤ c) : x * x + c ≤ c * c + x := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd]
  cases d with
  | zero => exact Nat.le_of_eq (by lib_nat)
  | succ d =>
    have e1 : x * x + (x + (d + 1)) = x * x + x + (d + 1) := by lib_nat
    have e2 : (x + (d + 1)) * (x + (d + 1)) + x = x * x + x + ((d + 1) + (2 * x * (d + 1) + d * (d + 1))) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem pair_le (Q : Nat → Bool) (s c : Nat) (h : cX Q s ≤ c) : 2 * pX Q s + c ≤ c * c := by
  have ex := pX_exact Q s
  have sm := sq_mono (cX Q s) c h
  rw [← ex] at sm
  have e : 2 * pX Q s + cX Q s + c = cX Q s + (2 * pX Q s + c) := by
    generalize 2 * pX Q s = a; generalize cX Q s = b; lib_nat
  rw [e, Nat.add_comm (c * c)] at sm
  exact le_cancel_l _ _ _ sm

theorem term_le (f : Nat → Nat) (k : Nat) : ∀ K, k < K → f k ≤ gsum f K
  | 0, h => absurd h (Nat.not_lt_zero k)
  | K + 1, h => by
    show f k ≤ gsum f K + f K
    match Nat.lt_or_ge k K with
    | Or.inl l => exact Nat.le_trans (term_le f k K l) (Nat.le_add_right _ _)
    | Or.inr g =>
      have e : k = K := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [e]; exact Nat.le_add_left _ _

theorem all_pairs : ∀ s, 2 * pX (fun _ => true) s + s = s * s := by
  intro s
  have ex := pX_exact (fun _ => true) s
  have hc : cX (fun _ => true) s = s := by
    show gsum (fun _ => 1) s = s
    rw [gsum_const, Nat.mul_one]
  rw [hc] at ex; exact ex

/-- **Pair covering bound.** -/
theorem pair_cover (s c K : Nat) (H : Nat → Nat → Bool) (hc : ∀ k, k < K → cX (H k) s ≤ c)
    (hcov : ∀ i j, i < j → j < s → ∃ k, k < K ∧ H k i = true ∧ H k j = true) :
    s * s + K * c ≤ s + K * (c * c) := by
  have h1 : pX (fun _ => true) s ≤ gsum (fun k => pX (H k) s) K := by
    have step : pX (fun _ => true) s ≤ gsum (fun j => gsum (fun j' => gsum (fun k => ind (H k j' && H k j)) K) j) s :=
      gsum_le _ _ s (fun j hj => gsum_le _ _ j (fun j' hj' => by
        obtain ⟨k, hk, a, b⟩ := hcov j' j hj' hj
        have t := term_le (fun k => ind (H k j' && H k j)) k K hk
        rw [a, b] at t
        exact t))
    refine Nat.le_trans step (Nat.le_of_eq ?_)
    rw [gsum_congr _ (fun j => gsum (fun k => gsum (fun j' => ind (H k j' && H k j)) j) K) s
      (fun j _ => gsum_swap (fun j' k => ind (H k j' && H k j)) K j)]
    exact gsum_swap (fun j k => gsum (fun j' => ind (H k j' && H k j)) j) K s
  have h2 : gsum (fun k => 2 * pX (H k) s + c) K ≤ gsum (fun _ => c * c) K :=
    gsum_le _ _ K (fun k hk => pair_le (H k) s c (hc k hk))
  rw [gsum_add, gsum_const, gsum_const] at h2
  have h3 : gsum (fun k => 2 * pX (H k) s) K = 2 * gsum (fun k => pX (H k) s) K := LibAccHashAvg.gsum_mul 2 _ K
  rw [h3] at h2
  have ap := all_pairs s
  -- s*s = 2 P + s <= 2 sum + s ; 2 sum + K c <= K c c
  have h4 : s * s + K * c ≤ s + (2 * gsum (fun k => pX (H k) s) K + K * c) := by
    rw [← ap]
    have := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) (s + K * c)
    exact Nat.le_trans (Nat.le_of_eq (by generalize 2 * pX (fun _ => true) s = a; generalize K * c = b; lib_nat))
      (Nat.le_trans this (Nat.le_of_eq (by generalize 2 * gsum (fun k => pX (H k) s) K = a; generalize K * c = b; lib_nat)))
  exact Nat.le_trans h4 (Nat.add_le_add_left h2 s)

end LibAccPairCover

#print axioms LibAccPairCover.inner
#print axioms LibAccPairCover.ind_sq
#print axioms LibAccPairCover.pX_exact
#print axioms LibAccPairCover.sq_mono
#print axioms LibAccPairCover.pair_le
#print axioms LibAccPairCover.term_le
#print axioms LibAccPairCover.all_pairs
#print axioms LibAccPairCover.pair_cover
