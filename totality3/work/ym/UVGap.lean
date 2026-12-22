/-
  ym/UVGap — T45 / T45C, step CL5: the implication "uniform block steps + a criterion at the end => a gap in physical units".
  For every bare coupling b let t b k be the inverse-coupling parameter after k block steps.  Hypotheses, all uniform in b:
    gain     below the level T every step gains κ t² (CL1 and CL2; ym/UVRec.uv_bridge gives it from an error C t³)
    strong   above the level T the blocked correlations decay with fixed constants (the criterion of CL3)
    exact    a blocked correlation at distance s is the original one at distance 2^n s
  Conclusions:
    reach    a level T is reached after finitely many steps from every t_0 > 0
    phys_gap **for every b there is N(b) with corr(2^{N(b)} s)·2^s ≤ 2 for every s**: in units of the physical length
             2^{N(b)} the decay rate is the same number for every b
  The three hypotheses are open for the true 4D block map; this file proves only the implication.
  Lean 4 core only, no axioms.
-/
import ym.UVRec

namespace UVGap

open YMChain QBinom UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- every multiple of a positive element is exceeded -/
def Arch : Prop := ∀ x C : R, O.le K.zero x → x ≠ K.zero → ∃ n, ¬ O.le (sumN K (fun _ => x) n) C

theorem reach_or (κ T : R) (t : Nat → R)
    (gain : ∀ k, O.le (t k) T → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1))) : ∀ n,
    (∃ k, k ≤ n ∧ O.le T (t k)) ∨ (∀ k, k < n → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1)))
  | 0 => Or.inr (fun k h => absurd h (Nat.not_lt_zero k))
  | n + 1 => by
    cases reach_or κ T t gain n with
    | inl h =>
      obtain ⟨k, hk, hT⟩ := h
      exact Or.inl ⟨k, Nat.le_succ_of_le hk, hT⟩
    | inr h =>
      cases O.le_total (t n) T with
      | inr g => exact Or.inl ⟨n, Nat.le_succ n, g⟩
      | inl g =>
        refine Or.inr (fun k hk => ?_)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
        | inl hl => exact h k hl
        | inr he => rw [he]; exact gain n g

/-- **the level T is reached after finitely many steps** -/
theorem reach (harch : Arch K O) (κ T : R) (hκ : O.le K.zero κ) (t : Nat → R) (ht0 : O.le K.zero (t 0))
    (hne : K.mul κ (K.mul (t 0) (t 0)) ≠ K.zero)
    (gain : ∀ k, O.le (t k) T → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1))) : ∃ n, O.le T (t n) := by
  obtain ⟨n, hn⟩ := harch _ T (O.mul_nonneg _ _ hκ (O.mul_nonneg _ _ ht0 ht0)) hne
  cases reach_or K O κ T t gain n with
  | inl h =>
    obtain ⟨k, _, hT⟩ := h
    exact ⟨k, hT⟩
  | inr h =>
    refine ⟨n, ?_⟩
    have s := steps K O κ hκ t ht0 n h
    have l : O.le (sumN K (fun _ => K.mul κ (K.mul (t 0) (t 0))) n) (t n) := by
      refine O.le_trans _ _ _ ?_ s
      exact of_cert K O _ _ _ ht0 (by lib_ring)
    cases O.le_total T (sumN K (fun _ => K.mul κ (K.mul (t 0) (t 0))) n) with
    | inl g => exact O.le_trans _ _ _ g l
    | inr g => exact absurd g hn

/-- **decay at the same rate in physical units for every bare coupling** -/
theorem phys_gap (harch : Arch K O) {B : Type} (κ T two : R) (hκ : O.le K.zero κ) (t : B → Nat → R)
    (corr : B → Nat → Nat → R) (pow2 : Nat → R) (ht0 : ∀ b, O.le K.zero (t b 0))
    (hne : ∀ b, K.mul κ (K.mul (t b 0) (t b 0)) ≠ K.zero)
    (gain : ∀ b k, O.le (t b k) T → O.le (K.add (t b k) (K.mul κ (K.mul (t b k) (t b k)))) (t b (k + 1)))
    (strong : ∀ b n, O.le T (t b n) → ∀ s, O.le (K.mul (corr b n s) (pow2 s)) two)
    (exact_block : ∀ b n s, corr b n s = corr b 0 (2 ^ n * s)) :
    ∀ b, ∃ N, ∀ s, O.le (K.mul (corr b 0 (2 ^ N * s)) (pow2 s)) two := by
  intro b
  obtain ⟨N, hN⟩ := reach K O harch κ T hκ (t b) (ht0 b) (hne b) (gain b)
  exact ⟨N, fun s => by rw [← exact_block b N s]; exact strong b N hN s⟩

end UVGap

#print axioms UVGap.reach_or
#print axioms UVGap.reach
#print axioms UVGap.phys_gap
