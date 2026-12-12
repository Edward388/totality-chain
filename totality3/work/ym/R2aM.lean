/-
  ym/R2aM — T45, G56e-4b5 [T1] (R2a-6): the odd index m of the (R2a) window.
      first_m   3 ≤ N·u  ⇒  ∃ m₀, 3 ≤ m₀·u ∧ m₀·u ≤ 3 + u        (u ≥ 0; induction on N with le_total)
      par       ∀ n, ∃ k, n = 2k ∨ n = 2k + 1
      odd_m     3 ≤ N·u  ⇒  ∃ k, 3 ≤ (2k+1)·u ∧ (2k+1)·u ≤ 3 + 2u
  Lean 4 core only, no axioms.
-/
import ym.R2aPos

namespace R2aM

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem first_m (h1 : O.le K.zero K.one) (u : R) (hu : O.le K.zero u) : ∀ N,
    O.le (cN K 3) (K.mul (cN K N) u) →
      ∃ m₀, O.le (cN K 3) (K.mul (cN K m₀) u) ∧ O.le (K.mul (cN K m₀) u) (K.add (cN K 3) u)
  | 0, h => ⟨0, h, O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by show K.mul K.zero u = K.add K.zero K.zero; lib_ring))
      (O.add_le_add _ _ _ _ (B2Box.cN_nn K O h1 3) hu)⟩
  | N + 1, h => by
    cases O.le_total (cN K 3) (K.mul (cN K N) u) with
    | inl h3 => exact first_m h1 u hu N h3
    | inr h3 =>
      refine ⟨N + 1, h, ?_⟩
      have s := O.add_le_add _ _ _ _ h3 (O.le_refl u)
      exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by show K.mul (K.add K.one (cN K N)) u = _; lib_ring)) s

theorem par : ∀ n : Nat, ∃ k, n = 2 * k ∨ n = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    cases par n with
    | intro k hk =>
      cases hk with
      | inl h => exact ⟨k, Or.inr (congrArg (· + 1) h)⟩
      | inr h => exact ⟨k + 1, Or.inl (by rw [h]; rfl)⟩

theorem e2 (u : R) : K.add (K.add (cN K 3) u) u = K.add (cN K 3) (K.mul (cN K 2) u) := by
  show K.add (K.add (cN K 3) u) u = K.add (cN K 3) (K.mul (K.add K.one (K.add K.one K.zero)) u)
  lib_ring

theorem odd_m (h1 : O.le K.zero K.one) (u : R) (hu : O.le K.zero u) (N : Nat) (hN : O.le (cN K 3) (K.mul (cN K N) u)) :
    ∃ k, O.le (cN K 3) (K.mul (cN K (2 * k + 1)) u)
      ∧ O.le (K.mul (cN K (2 * k + 1)) u) (K.add (cN K 3) (K.mul (cN K 2) u)) := by
  cases first_m K O h1 u hu N hN with
  | intro m₀ hm =>
    cases par m₀ with
    | intro k hk =>
      cases hk with
      | inl h =>
        rw [h] at hm
        have ea : K.mul (cN K (2 * k + 1)) u = K.add (K.mul (cN K (2 * k)) u) u := by
          show K.mul (K.add K.one (cN K (2 * k))) u = _
          lib_ring
        refine ⟨k, ?_, ?_⟩
        · have s := O.add_le_add _ _ _ _ hm.1 hu
          rw [ea]
          exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s
        · have s := O.add_le_add _ _ _ _ hm.2 (O.le_refl u)
          rw [ea, ← e2 K u]
          exact s
      | inr h =>
        rw [h] at hm
        refine ⟨k, hm.1, O.le_trans _ _ _ hm.2 ?_⟩
        have s := O.add_le_add _ _ _ _ (O.le_refl (K.add (cN K 3) u)) hu
        rw [← e2 K u]
        exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s

end R2aM

#print axioms R2aM.first_m
#print axioms R2aM.par
#print axioms R2aM.e2
#print axioms R2aM.odd_m
