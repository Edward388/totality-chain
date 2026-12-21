/-
  lib/acc/AccPrgHyb.lean — T46 shared library, P vs NP cell 4 (A3-EW), Murray–Williams split with window 5 (REQUESTS
  2026-12-19 19:28): the counting core of Yao's hybrid argument. For any sequence h of hybrid counts, a total gap of more
  than m·δ between hybrid 0 and hybrid m forces a gap of more than δ between two neighbours (in either direction).
    succ_mul'      (m + 1)·δ = m·δ + δ
    hyb_down       h m + m·δ < h 0 ⇒ ∃ i < m, h (i+1) + δ < h i
    hyb_up         h 0 + m·δ < h m ⇒ ∃ i < m, h i + δ < h (i+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMWMA

namespace LibAccPrgHyb

theorem succ_mul' (m d : Nat) : (m + 1) * d = m * d + d := Nat.succ_mul m d

/-- **Hybrid argument, decreasing.** -/
theorem hyb_down (h : Nat → Nat) (d : Nat) : ∀ m, h m + m * d < h 0 → ∃ i, i < m ∧ h (i + 1) + d < h i
  | 0, hl => absurd (show h 0 < h 0 by rw [Nat.zero_mul, Nat.add_zero] at hl; exact hl) (Nat.lt_irrefl _)
  | m + 1, hl => by
    cases hc : Nat.decLt (h (m + 1) + d) (h m) with
    | isTrue hh => exact ⟨m, Nat.lt_succ_self m, hh⟩
    | isFalse hn =>
      have h1 : h m ≤ h (m + 1) + d := Nat.ge_of_not_lt hn
      have h2 : h m + m * d < h 0 := by
        refine Nat.lt_of_le_of_lt ?_ hl
        rw [succ_mul']
        generalize h m = A at h1 ⊢; generalize h (m + 1) = B at h1 ⊢; generalize m * d = C
        exact Nat.le_trans (Nat.add_le_add_right h1 C) (Nat.le_of_eq (show B + d + C = B + (C + d) by lib_nat))
      match hyb_down h d m h2 with
      | ⟨i, hi, hg⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, hg⟩

/-- **Hybrid argument, increasing.** -/
theorem hyb_up (h : Nat → Nat) (d : Nat) : ∀ m, h 0 + m * d < h m → ∃ i, i < m ∧ h i + d < h (i + 1)
  | 0, hl => absurd (show h 0 < h 0 by rw [Nat.zero_mul, Nat.add_zero] at hl; exact hl) (Nat.lt_irrefl _)
  | m + 1, hl => by
    cases hc : Nat.decLt (h m + d) (h (m + 1)) with
    | isTrue hh => exact ⟨m, Nat.lt_succ_self m, hh⟩
    | isFalse hn =>
      have h1 : h (m + 1) ≤ h m + d := Nat.ge_of_not_lt hn
      have h2 : h 0 + m * d < h m := by
        have hl' : h 0 + (m * d + d) < h (m + 1) := by rw [← succ_mul']; exact hl
        generalize h m = A at h1 ⊢; generalize h (m + 1) = B at h1 hl' ⊢; generalize h 0 = Z at hl' ⊢; generalize m * d = C at hl' ⊢
        have h3 : Z + C + d < A + d :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_eq (show Z + C + d = Z + (C + d) by lib_nat)) hl') h1
        exact Nat.lt_of_add_lt_add_right h3
      match hyb_up h d m h2 with
      | ⟨i, hi, hg⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, hg⟩

end LibAccPrgHyb

#print axioms LibAccPrgHyb.succ_mul'
#print axioms LibAccPrgHyb.hyb_down
#print axioms LibAccPrgHyb.hyb_up
