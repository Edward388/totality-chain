/-
  lib/acc/AccChargeK.lean — T46 shared library, P vs NP cell 5' (round 770). **Exact charging without floors.**
  Every d with 0 < d <= n divides n! (fct_dvd). If K > 0 is divisible by every q_g and every |G| + 1, each gate g
  satisfies q_g * A_g <= sum over its partners G of Y(g, G) with |G| + 1 <= 6 q_g, and the gates together have
  sum_g Y(g, G) <= |G|^2, then sum_g A_g <= 6 sum_G |G| (charge_exact). Unlike AccCharge this has no per-gate floor
  error, so it also covers charges split over many partner families (weight-3 inputs of mixed-weight gates).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3XorW
namespace LibAccChargeK
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccHashSum (gsum_swap)

def fct : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fct n

theorem fct_dvd : ∀ n d, 0 < d → d ≤ n → ∃ k, fct n = d * k
  | 0, d, hd, h => absurd (Nat.lt_of_lt_of_le hd h) (Nat.lt_irrefl 0)
  | n + 1, d, hd, h => by
    cases Nat.lt_or_ge d (n + 1) with
    | inl l =>
      obtain ⟨k, hk⟩ := fct_dvd n d hd (Nat.le_of_lt_succ l)
      refine ⟨(n + 1) * k, ?_⟩
      show (n + 1) * fct n = d * ((n + 1) * k)
      rw [hk]; generalize n + 1 = m; lib_nat
    | inr g =>
      have e : d = n + 1 := Nat.le_antisymm h g
      exact ⟨fct n, by rw [e]; rfl⟩

theorem fct_pos : ∀ n, 0 < fct n
  | 0 => Nat.succ_pos 0
  | n + 1 => by
    show 0 < (n + 1) * fct n
    have a := fct_pos n
    obtain ⟨k, hk⟩ := Nat.le.dest a
    have e : fct n = k + 1 := by rw [← hk, Nat.add_comm]
    rw [e, Nat.mul_succ]; exact Nat.lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_left _ _)

theorem cancel (k a b : Nat) (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr g => exact g
  | inl l =>
    exfalso
    have a1 : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k l
    have e : k * (b + 1) = k * b + k := Nat.mul_succ k b
    rw [e] at a1
    have a2 : k * b + k ≤ k * b := Nat.le_trans a1 h
    have a3 : k ≤ 0 := by
      have := LibAccPeel.add_le_cancel k 0 (k * b) (by rw [Nat.add_comm k, Nat.zero_add]; exact a2)
      exact this
    exact absurd (Nat.lt_of_lt_of_le hk a3) (Nat.lt_irrefl 0)

/-- **Exact charging.** -/
theorem charge_exact (r K : Nat) (A q z : Nat → Nat) (Y : Nat → Nat → Nat) (c : Nat → Nat → Bool)
    (hK : 0 < K) (hq0 : ∀ g, g < r → 0 < q g)
    (aq : Nat → Nat) (haq : ∀ g, g < r → q g * aq g = K)
    (bz : Nat → Nat) (hbz : ∀ G, G < r → (z G + 1) * bz G = K)
    (hA : ∀ g, g < r → q g * A g ≤ gsum (fun G => cond (c g G) (Y g G) 0) r)
    (hc : ∀ g G, g < r → G < r → c g G = true → z G + 1 ≤ 6 * q g)
    (hY : ∀ G, G < r → gsum (fun g => Y g G) r ≤ z G * z G) :
    gsum A r ≤ 6 * gsum z r := by
  -- per gate: K * A g <= sum_G 6 * bz G * Y g G
  have ab : ∀ g G, g < r → G < r → c g G = true → aq g ≤ 6 * bz G := by
    intro g G hg hG hc'
    apply cancel (q g) _ _ (hq0 g hg)
    rw [haq g hg]
    have h1 : K = (z G + 1) * bz G := (hbz G hG).symm
    have h2 : (z G + 1) * bz G ≤ (6 * q g) * bz G := Nat.mul_le_mul_right _ (hc g G hg hG hc')
    have e : (6 * q g) * bz G = q g * (6 * bz G) := by generalize q g = x; generalize bz G = y; lib_nat
    rw [h1]; rw [e] at h2; exact h2
  have per : ∀ g, g < r → K * A g ≤ gsum (fun G => 6 * bz G * Y g G) r := by
    intro g hg
    have e : K * A g = aq g * (q g * A g) := by rw [← haq g hg]; generalize q g = x; generalize aq g = y; lib_nat
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (hA g hg)) ?_
    rw [← gsum_mul]
    exact gsum_le _ _ r (fun G hG => by
      cases hcg : c g G
      · show aq g * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _
      · show aq g * Y g G ≤ 6 * bz G * Y g G
        exact Nat.mul_le_mul_right _ (ab g G hg hG hcg))
  have tot : K * gsum A r ≤ K * (6 * gsum z r) := by
    rw [← gsum_mul]
    refine Nat.le_trans (gsum_le _ _ r per) ?_
    rw [gsum_swap (fun g G => 6 * bz G * Y g G) r r]
    have e2 : K * (6 * gsum z r) = gsum (fun G => 6 * (K * z G)) r := by
      rw [← gsum_mul, ← gsum_mul]; exact gsum_congr _ _ r (fun G _ => by generalize z G = x; lib_nat)
    rw [e2]
    refine gsum_le _ _ r (fun G hG => ?_)
    rw [gsum_mul]
    have e3 : 6 * (K * z G) = 6 * bz G * ((z G + 1) * z G) := by
      rw [← hbz G hG]; generalize bz G = y; generalize z G = x; lib_nat
    rw [e3]
    refine Nat.mul_le_mul_left _ (Nat.le_trans (hY G hG) ?_)
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact cancel K _ _ hK tot

end LibAccChargeK

#print axioms LibAccChargeK.fct
#print axioms LibAccChargeK.fct_dvd
#print axioms LibAccChargeK.fct_pos
#print axioms LibAccChargeK.cancel
#print axioms LibAccChargeK.charge_exact
