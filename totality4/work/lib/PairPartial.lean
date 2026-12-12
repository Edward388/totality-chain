/-
  lib/PairPartial.lean — T46 shared library (G2003, for agent3 G56e-4b5): partial sums from pair sums.

  Ordered commutative ring, T : Nat → R, S N = Σ_{i<N} T i (LibA0Telescope.ssum):
    ssum_pair      S (2n) = Σ_{t<n} (T(2t) + T(2t+1))
    half_cases     every N is 2k or 2k + 1
    pair_partial   T(2t) + T(2t+1) ≥ 0 and T(2t) ≥ 0 for all t ⇒ S N ≥ 0 for all N
    pair_weighted  … and w nonincreasing, w ≥ 0 ⇒ Σ_{i<N} T i·w i ≥ 0     (via LibAbelSum.abel_lower)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AbelSum

namespace LibPairPartial
open DetChain LibRing YMChain LibA0Telescope LibAbelSum

variable {R : Type} (K : CRing R) (T : Nat → R)

theorem ssum_pair : ∀ n, ssum K T (2 * n) = ssum K (fun t => K.add (T (2 * t)) (T (2 * t + 1))) n
  | 0 => rfl
  | n + 1 => by
    show K.add (K.add (ssum K T (2 * n)) (T (2 * n))) (T (2 * n + 1))
      = K.add (ssum K (fun t => K.add (T (2 * t)) (T (2 * t + 1))) n) (K.add (T (2 * n)) (T (2 * n + 1)))
    rw [ssum_pair n]; lib_ring

theorem half_cases : ∀ N, ∃ k, N = 2 * k ∨ N = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | N + 1 => by
    obtain ⟨k, h⟩ := half_cases N
    cases h with
    | inl h => exact ⟨k, Or.inr (by rw [h])⟩
    | inr h => exact ⟨k + 1, Or.inl (by rw [h]; rfl)⟩

variable (O : ORing K)

theorem ssum_nn (f : Nat → R) (hf : ∀ t, O.le K.zero (f t)) : ∀ n, O.le K.zero (ssum K f n)
  | 0 => O.le_refl _
  | n + 1 => by
    have h := O.add_le_add _ _ _ _ (ssum_nn f hf n) (hf n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
    exact h

/-- **Pair sums give nonnegative partial sums.** -/
theorem pair_partial (hP : ∀ t, O.le K.zero (K.add (T (2 * t)) (T (2 * t + 1))))
    (hE : ∀ t, O.le K.zero (T (2 * t))) (N : Nat) : O.le K.zero (ssum K T N) := by
  obtain ⟨k, h⟩ := half_cases N
  have h2 : O.le K.zero (ssum K T (2 * k)) := by
    rw [ssum_pair K T k]; exact ssum_nn K O _ hP k
  cases h with
  | inl h => rw [h]; exact h2
  | inr h =>
    rw [h]
    show O.le K.zero (K.add (ssum K T (2 * k)) (T (2 * k)))
    have e := O.add_le_add _ _ _ _ h2 (hE k)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at e
    exact e

/-- **Weighted version** (nonincreasing nonnegative weights). -/
theorem pair_weighted (hP : ∀ t, O.le K.zero (K.add (T (2 * t)) (T (2 * t + 1))))
    (hE : ∀ t, O.le K.zero (T (2 * t))) (w : Nat → R) (N : Nat)
    (hw : ∀ k, k < N → O.le (w (k + 1)) (w k)) (hwN : O.le K.zero (w N)) :
    O.le K.zero (ssum K (fun k => K.mul (T k) (w k)) N) := by
  have h := abel_lower K T w O K.zero N hw hwN (fun k _ => pair_partial K T O hP hE k)
  rw [show K.mul K.zero (w 0) = K.zero by lib_ring] at h
  exact h

end LibPairPartial

#print axioms LibPairPartial.ssum_pair
#print axioms LibPairPartial.half_cases
#print axioms LibPairPartial.ssum_nn
#print axioms LibPairPartial.pair_partial
#print axioms LibPairPartial.pair_weighted
