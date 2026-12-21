/-
  lib/RangeB.lean — T46 shared library, cycle 136: Bool quantifiers over a range (∀ i < n, ∃ i < n) with soundness and completeness.

    allR p n, allR_spec, allR_of        allR p n = true ↔ ∀ i < n, p i = true  (both directions)
    anyR p n, anyR_spec, anyR_of        anyR p n = true ↔ ∃ i < n, p i = true  (both directions, extracting a witness)
    findR p n, findR_spec               first witness (if any)
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibRangeB

def allR (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => cond (p n) (allR p n) false

def anyR (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => cond (p n) true (anyR p n)

theorem allR_spec (p : Nat → Bool) : ∀ n, allR p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    unfold allR at h
    cases hp : p n
    · rw [hp] at h; exact Bool.noConfusion h
    · rw [hp] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hl => exact allR_spec p n h i hl
      | inr he => rw [he]; exact hp

theorem allR_of (p : Nat → Bool) : ∀ n, (∀ i, i < n → p i = true) → allR p n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold allR
    rw [h n (Nat.lt_succ_self n)]
    exact allR_of p n (fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem anyR_spec (p : Nat → Bool) : ∀ n, anyR p n = true → ∃ i, i < n ∧ p i = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    unfold anyR at h
    cases hp : p n
    · rw [hp] at h; obtain ⟨i, hi, e⟩ := anyR_spec p n h; exact ⟨i, Nat.lt_succ_of_lt hi, e⟩
    · exact ⟨n, Nat.lt_succ_self n, hp⟩

theorem anyR_of (p : Nat → Bool) : ∀ n, ∀ i, i < n → p i = true → anyR p n = true
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi, hpi => by
    unfold anyR
    cases hp : p n
    · cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hl => exact anyR_of p n i hl hpi
      | inr he => rw [he, hp] at hpi; exact Bool.noConfusion hpi
    · rfl

/-- Smallest witness (scanning from top to bottom, the last one remaining). -/
def findR (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => match findR p n with
    | some i => some i
    | none => cond (p n) (some n) none

theorem findR_spec (p : Nat → Bool) : ∀ n i, findR p n = some i → i < n ∧ p i = true
  | 0, i, h => nomatch (show (none : Option Nat) = some i from h)
  | n + 1, i, h => by
    unfold findR at h
    cases hf : findR p n with
    | some j =>
      rw [hf] at h
      have e : j = i := Option.some.inj (show some j = some i from h)
      obtain ⟨h1, h2⟩ := findR_spec p n j hf
      exact ⟨e ▸ Nat.lt_succ_of_lt h1, e ▸ h2⟩
    | none =>
      rw [hf] at h
      cases hp : p n
      · rw [hp] at h; exact nomatch (show (none : Option Nat) = some i from h)
      · rw [hp] at h
        have e : n = i := Option.some.inj (show some n = some i from h)
        exact ⟨e ▸ Nat.lt_succ_self n, e ▸ hp⟩

example : allR (fun i => Nat.blt (i * i) 200) 14 = true := by decide
example : ∃ i, i < 50 ∧ (fun i => Nat.beq (i * i) 1764) i = true := anyR_spec _ 50 (by decide)

end LibRangeB

#print axioms LibRangeB.allR_spec
#print axioms LibRangeB.allR_of
#print axioms LibRangeB.anyR_spec
#print axioms LibRangeB.anyR_of
#print axioms LibRangeB.findR_spec
