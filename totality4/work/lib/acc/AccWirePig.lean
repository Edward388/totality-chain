/-
  lib/acc/AccWirePig.lean — T46 shared library, P vs NP cell 5' (round 1150). Pigeonhole over fan-in classes: each
  gate lies in at most one class "fan-in exactly a + k" (le_one, zero_part), so the wires of the classes
  a, ..., a + K - 1 add up to at most all wires W (band_sum), and one class has K times its wires at most W
  (light_band, via exists_min and pig).
    zero_part, le_one, band_sum, exists_min, pig, light_band
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWireBand
namespace LibAccWirePig
set_option autoImplicit false
open LibAccSubXor (bne)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (gsum_const)
open LibAccHashSum (gsum_swap)
open LibAccHashAvg (gsum_le)
open LibAccMaxBound (cnt)
open LibAccWireBand (wSel)

theorem zero_part (c a : Nat) : ∀ K, a + K ≤ c → gsum (fun k => cond (Nat.beq c (a + k)) c 0) K = 0
  | 0, _ => rfl
  | K + 1, h => by
    show gsum (fun k => cond (Nat.beq c (a + k)) c 0) K + cond (Nat.beq c (a + K)) c 0 = 0
    have l : a + K < c := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h
    rw [bne c (a + K) (Nat.ne_of_gt l), zero_part c a K (Nat.le_of_lt l)]
    rfl

/-- **A gate lies in at most one fan-in class.** -/
theorem le_one (c a : Nat) : ∀ K, gsum (fun k => cond (Nat.beq c (a + k)) c 0) K ≤ c
  | 0 => Nat.zero_le c
  | K + 1 => by
    show gsum (fun k => cond (Nat.beq c (a + k)) c 0) K + cond (Nat.beq c (a + K)) c 0 ≤ c
    cases e : Nat.beq c (a + K)
    · exact le_one c a K
    · have ce := Nat.eq_of_beq_eq_true e
      rw [zero_part c a K (Nat.le_of_eq ce.symm)]
      exact Nat.le_of_eq (Nat.zero_add c)

/-- **The wires of the fan-in classes a, a + 1, ..., a + K - 1 add up to at most all wires.** -/
theorem band_sum (n : Nat) (S : Nat → Nat → Bool) (q : Nat → Bool) (a r K : Nat) :
    gsum (fun k => wSel n S (fun g => q g && Nat.beq (cnt (S g) n) (a + k)) r) K ≤ gsum (fun g => cnt (S g) n) r := by
  show gsum (fun k => gsum (fun g => cond (q g && Nat.beq (cnt (S g) n) (a + k)) (cnt (S g) n) 0) r) K ≤ _
  rw [gsum_swap (fun k g => cond (q g && Nat.beq (cnt (S g) n) (a + k)) (cnt (S g) n) 0) r K]
  refine gsum_le _ _ r (fun g _ => ?_)
  show gsum (fun k => cond (q g && Nat.beq (cnt (S g) n) (a + k)) (cnt (S g) n) 0) K ≤ cnt (S g) n
  cases q g
  · exact Nat.le_of_eq (Eq.trans (gsum_congr _ (fun _ => 0) K (fun _ _ => rfl)) (Eq.trans (gsum_const 0 K) (Nat.mul_zero K)))
      |> fun h => Nat.le_trans h (Nat.zero_le _)
  · exact le_one _ a K

theorem exists_min (x : Nat → Nat) : ∀ K, 1 ≤ K → ∃ k, k < K ∧ ∀ k', k' < K → x k ≤ x k'
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => ⟨0, Nat.lt_succ_self 0, fun k' l => by
      rw [Nat.le_antisymm (Nat.le_of_lt_succ l) (Nat.zero_le k')]; exact Nat.le_refl _⟩
  | K' + 2, _ => by
      obtain ⟨k, l, m⟩ := exists_min x (K' + 1) (Nat.succ_le_succ (Nat.zero_le K'))
      cases Nat.lt_or_ge (x (K' + 1)) (x k) with
      | inl lt => exact ⟨K' + 1, Nat.lt_succ_self _, fun k' l' => by
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l') with
          | .inl e => rw [e]; exact Nat.le_refl _
          | .inr l'' => exact Nat.le_trans (Nat.le_of_lt lt) (m k' l'')⟩
      | inr ge => exact ⟨k, Nat.lt_succ_of_lt l, fun k' l' => by
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l') with
          | .inl e => rw [e]; exact ge
          | .inr l'' => exact m k' l''⟩

/-- **Pigeonhole**: K numbers with sum at most W have one with K times it at most W. -/
theorem pig (x : Nat → Nat) (K W : Nat) (hK : 1 ≤ K) (h : gsum x K ≤ W) : ∃ k, k < K ∧ K * x k ≤ W := by
  obtain ⟨k, l, m⟩ := exists_min x K hK
  refine ⟨k, l, Nat.le_trans ?_ h⟩
  rw [← gsum_const (x k) K]
  exact gsum_le _ _ K (fun k' l' => m k' l')

/-- **A light fan-in class.** Among the classes a, ..., a + K - 1 (K >= 1) one has K times its wires at most W. -/
theorem light_band (n : Nat) (S : Nat → Nat → Bool) (q : Nat → Bool) (a r K : Nat) (hK : 1 ≤ K) :
    ∃ k, k < K ∧ K * wSel n S (fun g => q g && Nat.beq (cnt (S g) n) (a + k)) r ≤ gsum (fun g => cnt (S g) n) r :=
  pig _ K _ hK (band_sum n S q a r K)

end LibAccWirePig

#print axioms LibAccWirePig.zero_part
#print axioms LibAccWirePig.le_one
#print axioms LibAccWirePig.band_sum
#print axioms LibAccWirePig.exists_min
#print axioms LibAccWirePig.pig
#print axioms LibAccWirePig.light_band
