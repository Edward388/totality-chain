/-
  lib/acc/AccPhpEq.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 146 (D1 of OPEN_LEMMAS
  "Davenport"): a constructive pigeonhole principle that returns the colliding pair. If c i < M for all i ≤ M (M+1
  values in M boxes), then there are i < j ≤ M with c i = c j (php_eq). The proof searches the earlier values for
  c (M+1) by a finite decidable search (find_eq) and otherwise relabels the box M by the value c (M+1) and recurses;
  no excluded middle. Used for prefix sums: n ≥ |G| elements of a finite group have a zero-sum block.
    find_eq, php_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndMod3

namespace LibAccPhpEq

/-- search the first M values for v. -/
theorem find_eq (c : Nat → Nat) (v : Nat) : ∀ M, (∃ i, i < M ∧ c i = v) ∨ (∀ i, i < M → c i ≠ v)
  | 0 => Or.inr (fun i h => absurd h (Nat.not_lt_zero i))
  | M + 1 => match find_eq c v M with
    | Or.inl ⟨i, hi, he⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, he⟩
    | Or.inr hn => match Nat.decEq (c M) v with
      | isTrue he => Or.inl ⟨M, Nat.lt_succ_self M, he⟩
      | isFalse hne => Or.inr (fun i hi => (Nat.lt_or_ge i M).elim (fun h => hn i h)
          (fun h => (Nat.le_antisymm (Nat.le_of_lt_succ hi) h) ▸ hne))

/-- **Pigeonhole with the colliding pair.** -/
theorem php_eq : ∀ M (c : Nat → Nat), (∀ i, i ≤ M → c i < M) → ∃ i j, i < j ∧ j ≤ M ∧ c i = c j
  | 0, c, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | M + 1, c, h => match find_eq c (c (M + 1)) (M + 1) with
    | Or.inl ⟨i, hi, he⟩ => ⟨i, M + 1, hi, Nat.le_refl _, he⟩
    | Or.inr hn =>
      let c' : Nat → Nat := fun i => match Nat.decEq (c i) M with
        | isTrue _ => c (M + 1)
        | isFalse _ => c i
      have hc' : ∀ i, i ≤ M → c' i < M := fun i hi => by
        show (match Nat.decEq (c i) M with | isTrue _ => c (M + 1) | isFalse _ => c i) < M
        match Nat.decEq (c i) M with
        | isTrue e =>
          have hv : c (M + 1) ≠ M := fun ev => hn i (Nat.lt_succ_of_le hi) (e.trans ev.symm)
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h (M + 1) (Nat.le_refl _))) hv
        | isFalse ne => exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h i (Nat.le_succ_of_le hi))) ne
      match php_eq M c' hc' with
      | ⟨i, j, hij, hj, he⟩ => by
        have hi : i ≤ M := Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)
        refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
        revert he
        show (match Nat.decEq (c i) M with | isTrue _ => c (M + 1) | isFalse _ => c i) =
          (match Nat.decEq (c j) M with | isTrue _ => c (M + 1) | isFalse _ => c j) → c i = c j
        match Nat.decEq (c i) M, Nat.decEq (c j) M with
        | isTrue ei, isTrue ej => exact fun _ => ei.trans ej.symm
        | isTrue _, isFalse _ => exact fun e => absurd e.symm (hn j (Nat.lt_succ_of_le hj))
        | isFalse _, isTrue _ => exact fun e => absurd e (hn i (Nat.lt_succ_of_le hi))
        | isFalse _, isFalse _ => exact fun e => e

end LibAccPhpEq

#print axioms LibAccPhpEq.find_eq
#print axioms LibAccPhpEq.php_eq
