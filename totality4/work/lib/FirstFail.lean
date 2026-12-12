/-
  lib/FirstFail.lean — T46 shared library (G1987; generic form of agent3 ym/FJ5.split): the first bad index below n,
  found by induction on n, without choice and without decidability (only a dichotomy good e ∨ bad e, e.g. from le_total).

    first_fail     (∀ e, good e ∨ bad e) ⇒ ∀ n, (∀ e, e + 1 ≤ n → good e) ∨
                   ∃ f, f + 1 ≤ n ∧ (∀ e, e + 1 ≤ f → good e) ∧ bad f
    first_fail_dec decidable good: the same with bad = ¬ good
    all_good       (∀ e < n, good e ∨ bad e) and no bad index before n ⇒ all good below n
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibFirstFail

theorem le_cases (e n : Nat) (h : e + 1 ≤ n + 1) : e + 1 ≤ n ∨ e = n := by
  have h1 : e ≤ n := Nat.le_of_succ_le_succ h
  cases Nat.lt_or_ge e n with
  | inl hl => exact Or.inl hl
  | inr hg => exact Or.inr (Nat.le_antisymm h1 hg)

/-- **First bad index.** -/
theorem first_fail (good bad : Nat → Prop) (hgb : ∀ e, good e ∨ bad e) : ∀ n,
    (∀ e, e + 1 ≤ n → good e) ∨ ∃ f, f + 1 ≤ n ∧ (∀ e, e + 1 ≤ f → good e) ∧ bad f
  | 0 => Or.inl (fun e h => absurd h (Nat.not_succ_le_zero e))
  | n + 1 => by
    cases first_fail good bad hgb n with
    | inl hall =>
      cases hgb n with
      | inl hg =>
        refine Or.inl (fun e he => ?_)
        cases le_cases e n he with
        | inl hl => exact hall e hl
        | inr heq => rw [heq]; exact hg
      | inr hb => exact Or.inr ⟨n, Nat.le_refl _, hall, hb⟩
    | inr hex =>
      match hex with
      | ⟨f, hf, hgf, hbf⟩ => exact Or.inr ⟨f, Nat.le_succ_of_le hf, hgf, hbf⟩

/-- Decidable form: bad = ¬ good. -/
theorem first_fail_dec (good : Nat → Prop) [DecidablePred good] (n : Nat) :
    (∀ e, e + 1 ≤ n → good e) ∨ ∃ f, f + 1 ≤ n ∧ (∀ e, e + 1 ≤ f → good e) ∧ ¬ good f :=
  first_fail good (fun e => ¬ good e) (fun e => if h : good e then Or.inl h else Or.inr h) n

/-- No bad index below n ⇒ all good below n. -/
theorem all_good (good bad : Nat → Prop) (hgb : ∀ e, good e ∨ bad e) (n : Nat)
    (hnb : ∀ f, f + 1 ≤ n → (∀ e, e + 1 ≤ f → good e) → bad f → False) :
    ∀ e, e + 1 ≤ n → good e := by
  cases first_fail good bad hgb n with
  | inl h => exact h
  | inr hex =>
    match hex with
    | ⟨f, hf, hgf, hbf⟩ => exact absurd hbf (fun hb => hnb f hf hgf hb)

end LibFirstFail

#print axioms LibFirstFail.le_cases
#print axioms LibFirstFail.first_fail
#print axioms LibFirstFail.first_fail_dec
#print axioms LibFirstFail.all_good
