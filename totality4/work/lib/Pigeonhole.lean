/-
  lib/Pigeonhole.lean — T46 shared library (G1515d1a): the pigeonhole principle on Nat ranges.

    inj_le     f injective on [0, N) with values < M  ⇒  N ≤ M
    collide    f : [0, N) → [0, M) with M < N  ⇒  ∃ i < j < N, f i = f j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRel

namespace LibPigeonhole

theorem ne_of_beq_false {x y : Nat} (h : Nat.beq x y = false) : x ≠ y := Nat.ne_of_beq_eq_false h

theorem lt_of_le_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl h => exact h
  | inr h => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h1) h) h2

theorem inj_le : ∀ (N M : Nat) (f : Nat → Nat), (∀ i, i < N → f i < M) →
    (∀ i j, i < N → j < N → f i = f j → i = j) → N ≤ M
  | 0, M, _, _, _ => Nat.zero_le M
  | N + 1, 0, f, hf, _ => absurd (hf 0 (Nat.zero_lt_succ N)) (Nat.not_lt_zero _)
  | N + 1, M + 1, f, hf, hinj => by
    let g : Nat → Nat := fun i => cond (Nat.beq (f i) M) (f N) (f i)
    have hfN : ∀ i, i < N → f i = M → f N < M := fun i hi he => by
      refine lt_of_le_ne (hf N (Nat.lt_succ_self N)) (fun e => ?_)
      have := hinj i N (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self N) (he.trans e.symm)
      exact Nat.lt_irrefl N (this ▸ hi)
    have hg : ∀ i, i < N → g i < M := fun i hi => by
      show cond (Nat.beq (f i) M) (f N) (f i) < M
      cases e : Nat.beq (f i) M
      · exact lt_of_le_ne (hf i (Nat.lt_succ_of_lt hi)) (ne_of_beq_false e)
      · exact hfN i hi (Nat.eq_of_beq_eq_true e)
    have hginj : ∀ i j, i < N → j < N → g i = g j → i = j := fun i j hi hj hij => by
      have hi' := Nat.lt_succ_of_lt hi
      have hj' := Nat.lt_succ_of_lt hj
      have hN := Nat.lt_succ_self N
      revert hij
      show cond (Nat.beq (f i) M) (f N) (f i) = cond (Nat.beq (f j) M) (f N) (f j) → i = j
      cases ei : Nat.beq (f i) M <;> cases ej : Nat.beq (f j) M <;> intro hij
      · exact hinj i j hi' hj' hij
      · have := hinj N i hN hi' hij.symm; exact absurd (this ▸ hi) (Nat.lt_irrefl N)
      · have := hinj N j hN hj' hij; exact absurd (this ▸ hj) (Nat.lt_irrefl N)
      · exact hinj i j hi' hj' ((Nat.eq_of_beq_eq_true ei).trans (Nat.eq_of_beq_eq_true ej).symm)
    exact Nat.succ_le_succ (inj_le N M g hg hginj)

theorem search (f : Nat → Nat) (v : Nat) : ∀ N, (∃ i, i < N ∧ f i = v) ∨ (∀ i, i < N → f i ≠ v)
  | 0 => Or.inr (fun i hi => absurd hi (Nat.not_lt_zero i))
  | N + 1 => by
    cases search f v N with
    | inl h => obtain ⟨i, hi, he⟩ := h; exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, he⟩
    | inr h =>
      cases Nat.decEq (f N) v with
      | isTrue e => exact Or.inl ⟨N, Nat.lt_succ_self N, e⟩
      | isFalse ne =>
        exact Or.inr (fun i hi => by
          cases Nat.lt_or_ge i N with
          | inl hl => exact h i hl
          | inr hg =>
            have : i = N := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
            rw [this]; exact ne)

theorem collide : ∀ (N M : Nat) (f : Nat → Nat), (∀ i, i < N → f i < M) → M < N →
    ∃ i j, i < N ∧ j < N ∧ i ≠ j ∧ f i = f j
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, 0, f, hf, _ => absurd (hf 0 (Nat.zero_lt_succ N)) (Nat.not_lt_zero _)
  | N + 1, M + 1, f, hf, hMN => by
    cases search f (f N) N with
    | inl h =>
      obtain ⟨i, hi, he⟩ := h
      exact ⟨i, N, Nat.lt_succ_of_lt hi, Nat.lt_succ_self N, Nat.ne_of_lt hi, he⟩
    | inr hne =>
      have hfN : f N ≠ M → f N < M := fun h => lt_of_le_ne (hf N (Nat.lt_succ_self N)) h
      let g : Nat → Nat := fun i => cond (Nat.beq (f i) M) (f N) (f i)
      have hg : ∀ i, i < N → g i < M := fun i hi => by
        show cond (Nat.beq (f i) M) (f N) (f i) < M
        cases e : Nat.beq (f i) M
        · exact lt_of_le_ne (hf i (Nat.lt_succ_of_lt hi)) (ne_of_beq_false e)
        · exact hfN (fun h => hne i hi ((Nat.eq_of_beq_eq_true e).trans h.symm))
      obtain ⟨i, j, hi, hj, hij, he⟩ := collide N M g hg (Nat.lt_of_succ_lt_succ hMN)
      have hi' := Nat.lt_succ_of_lt hi
      have hj' := Nat.lt_succ_of_lt hj
      revert he
      show cond (Nat.beq (f i) M) (f N) (f i) = cond (Nat.beq (f j) M) (f N) (f j) → _
      cases ei : Nat.beq (f i) M <;> cases ej : Nat.beq (f j) M <;> intro he
      · exact ⟨i, j, hi', hj', hij, he⟩
      · exact absurd (show f i = f N from he) (hne i hi)
      · exact absurd (show f j = f N from he.symm) (hne j hj)
      · exact ⟨i, j, hi', hj', hij, (Nat.eq_of_beq_eq_true ei).trans (Nat.eq_of_beq_eq_true ej).symm⟩

end LibPigeonhole

#print axioms LibPigeonhole.inj_le
#print axioms LibPigeonhole.search
#print axioms LibPigeonhole.collide

#print axioms LibPigeonhole.ne_of_beq_false
#print axioms LibPigeonhole.lt_of_le_ne
