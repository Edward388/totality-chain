/-
  ns/Pigeon.lean — T37 cycle 1736 (goal G852a): the discrete core of Bolzano–Weierstrass used as a compactness
  substitute for the continuous-time limit: if f 0, …, f n all lie in {0, …, n − 1} (n boxes of a δ-grid of a
  bounded interval) then two of them coincide. Lean 4 core, hand proofs (bounded Boolean search), no axioms.
-/
namespace Pigeon

/-- Is v among f 0, …, f (k − 1)? -/
def search (f : Nat → Nat) (v : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => search f v k || Nat.beq (f k) v

theorem beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq_eq a b h)

theorem beq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl a

theorem or_cases : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

theorem search_true (f : Nat → Nat) (v : Nat) : ∀ k, search f v k = true → ∃ i, i < k ∧ f i = v
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    cases or_cases h with
    | inl h1 =>
      cases search_true f v k h1 with
      | intro i hi => exact ⟨i, Nat.lt_succ_of_lt hi.1, hi.2⟩
    | inr h2 => exact ⟨k, Nat.lt_succ_self k, beq_eq _ _ h2⟩

theorem search_false (f : Nat → Nat) (v : Nat) : ∀ k, search f v k = false → ∀ i, i < k → f i ≠ v
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi, e => by
    cases h1 : search f v k with
    | true =>
      have : search f v (k + 1) = true := by show (search f v k || Nat.beq (f k) v) = true; rw [h1]; rfl
      rw [h] at this; exact Bool.noConfusion this
    | false =>
      cases Nat.lt_or_ge i k with
      | inl hl => exact search_false f v k h1 i hl e
      | inr hg =>
        have hik : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        have hb : Nat.beq (f k) v = true := by rw [← hik, e]; exact beq_refl v
        have : search f v (k + 1) = true := by show (search f v k || Nat.beq (f k) v) = true; rw [h1, hb]; rfl
        rw [h] at this; exact Bool.noConfusion this

theorem lt_of_lt_succ_ne {a n : Nat} (h : a < n + 1) (hn : a ≠ n) : a < n := by
  cases Nat.lt_or_ge a n with
  | inl hl => exact hl
  | inr hg => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) hg) hn

/-- **Pigeonhole.** -/
theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    cases hs : search f (f (n + 1)) (n + 1) with
    | true =>
      cases search_true f _ _ hs with
      | intro i hi => exact ⟨i, n + 1, hi.1, Nat.le_refl _, hi.2⟩
    | false =>
      have hne := search_false f _ _ hs
      let v := f (n + 1)
      let g : Nat → Nat := fun i => cond (Nat.beq (f i) n) v (f i)
      have hg : ∀ i, i ≤ n → g i < n := by
        intro i hi
        have hfi := h i (Nat.le_succ_of_le hi)
        have hv := h (n + 1) (Nat.le_refl _)
        cases e : Nat.beq (f i) n with
        | true =>
          have fin : f i = n := beq_eq _ _ e
          show cond (Nat.beq (f i) n) v (f i) < n
          rw [e]
          show f (n + 1) < n
          exact lt_of_lt_succ_ne hv (fun ev => hne i (Nat.lt_succ_of_le hi) (by rw [fin]; exact ev.symm))
        | false =>
          show cond (Nat.beq (f i) n) v (f i) < n
          rw [e]
          show f i < n
          exact lt_of_lt_succ_ne hfi (fun en => by rw [en, beq_refl] at e; exact Bool.noConfusion e)
      cases pigeon n g hg with
      | intro i hij =>
        cases hij with
        | intro j hj =>
          have hgij : g i = g j := hj.2.2
          refine ⟨i, j, hj.1, Nat.le_succ_of_le hj.2.1, ?_⟩
          cases ei : Nat.beq (f i) n with
          | true =>
            cases ej : Nat.beq (f j) n with
            | true => rw [beq_eq _ _ ei, beq_eq _ _ ej]
            | false =>
              have : v = f j := by
                have a : g i = v := by show cond (Nat.beq (f i) n) v (f i) = v; rw [ei]; rfl
                have b : g j = f j := by show cond (Nat.beq (f j) n) v (f j) = f j; rw [ej]; rfl
                rw [← a, ← b]; exact hgij
              exact absurd this.symm (hne j (Nat.lt_succ_of_le hj.2.1))
          | false =>
            cases ej : Nat.beq (f j) n with
            | true =>
              have : f i = v := by
                have a : g i = f i := by show cond (Nat.beq (f i) n) v (f i) = f i; rw [ei]; rfl
                have b : g j = v := by show cond (Nat.beq (f j) n) v (f j) = v; rw [ej]; rfl
                rw [← a, ← b]; exact hgij
              exact absurd this (hne i (Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hj.1 hj.2.1))))
            | false =>
              have a : g i = f i := by show cond (Nat.beq (f i) n) v (f i) = f i; rw [ei]; rfl
              have b : g j = f j := by show cond (Nat.beq (f j) n) v (f j) = f j; rw [ej]; rfl
              rw [← a, ← b]; exact hgij

end Pigeon

#print axioms Pigeon.search_true
#print axioms Pigeon.search_false
#print axioms Pigeon.pigeon
