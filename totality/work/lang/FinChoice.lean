/-
  lang/FinChoice — T49 (O3') (2): **finite choice without the choice axiom**: per-index existence below n gives
  one function (induction on n, the new value patched in with `if i = n`).
    fin_choice   (∀ i < n, ∃ q, P i q) ⇒ ∃ g, ∀ i < n, P i (g i)
  Used to assemble u(b) with W(b) = W(b₀) + p^k·u(b) from CastConst.cast_eq at every b.
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace FinChoice

theorem ite_t {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : c) : @ite α c d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hc => exact absurd h hc

theorem ite_f {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : ¬ c) : @ite α c d a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

theorem fin_choice {A : Type} (P : Nat → A → Prop) (a0 : A) :
    ∀ n, (∀ i, i < n → ∃ q, P i q) → ∃ g : Nat → A, ∀ i, i < n → P i (g i)
  | 0, _ => ⟨fun _ => a0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, h => by
    obtain ⟨g, hg⟩ := fin_choice P a0 n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    obtain ⟨q, hq⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun i => if i = n then q else g i, fun i hi => ?_⟩
    cases Nat.lt_or_ge i n with
    | inl hlt =>
      have hne : i ≠ n := fun e => Nat.lt_irrefl n (e ▸ hlt)
      show P i (if i = n then q else g i)
      rw [ite_f _ _ hne]; exact hg i hlt
    | inr hge =>
      have heq : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      show P i (if i = n then q else g i)
      rw [ite_t _ _ heq, heq]; exact hq

end FinChoice

#print axioms FinChoice.ite_t
#print axioms FinChoice.ite_f
#print axioms FinChoice.fin_choice
