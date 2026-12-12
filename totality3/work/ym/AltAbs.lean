/-
  ym/AltAbs — T45, G56e-4b5 (T1b): an alternating sum is bounded by the sum of termwise bounds.
      alt_abs   −a_i ≤ H_i ≤ a_i (all i)  ⇒  −Σ_{i<n} a_i ≤ Alt_n(H) ≤ Σ_{i<n} a_i
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.DiagCIg
import ym.BDom

namespace AltAbs

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sgn_cases : ∀ n, AltSplit.sgn K n = K.one ∨ AltSplit.sgn K n = K.neg K.one
  | 0 => Or.inl rfl
  | n + 1 => by
    rw [AltSplit.sgn_succ]
    cases sgn_cases n with
    | inl h => exact Or.inr (by rw [h])
    | inr h => exact Or.inl (by rw [h]; lib_ring)

theorem alt_abs (H a : Nat → R) (hlo : ∀ i, O.le (K.neg (a i)) (H i)) (hhi : ∀ i, O.le (H i) (a i)) : ∀ n,
    O.le (K.neg (sumN K a n)) (BooleAlt.alt K H n) ∧ O.le (BooleAlt.alt K H n) (sumN K a n)
  | 0 => by
    show O.le (K.neg K.zero) K.zero ∧ O.le K.zero K.zero
    refine ⟨N0Close.le_eq K O _ _ (by lib_ring), O.le_refl _⟩
  | n + 1 => by
    have ih := alt_abs H a hlo hhi n
    show O.le (K.neg (K.add (sumN K a n) (a n))) (K.add (BooleAlt.alt K H n) (K.mul (AltSplit.sgn K n) (H n)))
      ∧ O.le (K.add (BooleAlt.alt K H n) (K.mul (AltSplit.sgn K n) (H n))) (K.add (sumN K a n) (a n))
    have tb : O.le (K.neg (a n)) (K.mul (AltSplit.sgn K n) (H n)) ∧ O.le (K.mul (AltSplit.sgn K n) (H n)) (a n) := by
      cases sgn_cases K n with
      | inl h =>
        rw [h, K.one_mul]
        exact ⟨hlo n, hhi n⟩
      | inr h =>
        rw [h]
        refine ⟨?_, ?_⟩
        · apply DiagCIg.le_of_sub K O
          refine O.le_trans _ _ _ (BDom.subNN K O _ _ (hhi n)) (N0Close.le_eq K O _ _ ?_)
          lib_ring
        · apply DiagCIg.le_of_sub K O
          refine O.le_trans _ _ _ (BDom.subNN K O _ _ (hlo n)) (N0Close.le_eq K O _ _ ?_)
          lib_ring
    refine ⟨?_, O.add_le_add _ _ _ _ ih.2 tb.2⟩
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ ih.1 tb.1)

end AltAbs

#print axioms AltAbs.sgn_cases
#print axioms AltAbs.alt_abs
