/-
  ym/QuatUnit — T45, cycle 103 (Lad2/Lad4 constants): unit quaternions have |Re tr U|/2 ≤ 1.

  An element of SU(2) (and of its finite subgroup 2I) is a unit quaternion (a, b, c, d), a² + b² + c² + d² = 1, and
  Re tr U = 2a. In any ordered ring:
    sq_nn          0 ≤ x x
    sq_le_one      a a ≤ 1  ⇒  −1 ≤ a ≤ 1
    unit_t         a² + b² + c² + d² = 1  ⇒  −1 ≤ a ≤ 1
  So t = Re tr U/2 ∈ [−1, 1] for every SU(2) and 2I link variable, and WeightBound applies: the normalised Wilson weight is
  c₀ + f with c₀ = 1, −4β ≤ f ≤ 0, m = 1 − 4β — the Wilson-action constants for 2I (and SU(2)) in AreaG/GapG/GapZd.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.WeightBound

namespace QuatUnit

open YMChain Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_nn (x : R) : O.le K.zero (K.mul x x) := by
  cases O.le_total K.zero x with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have n := le_neg_of K O x h
    have := O.mul_nonneg _ _ n n
    rw [CenterExp.neg_mul_neg] at this; exact this

theorem sq_le_one (h1 : O.le K.zero K.one) (a : R) (h : O.le (K.mul a a) K.one) :
    O.le (K.neg K.one) a ∧ O.le a K.one := by
  constructor
  · cases O.le_total (K.neg K.one) a with
    | inl h' => exact h'
    | inr h' =>
      -- a ≤ −1: then −a ≥ 1 and (−a)·1 ≤ (−a)(−a) = a a ≤ 1, so −a ≤ 1, a ≥ −1
      have na : O.le K.one (K.neg a) := by
        have := neg_le_neg K O _ _ h'; rw [neg_neg' K] at this; exact this
      have na0 : O.le K.zero (K.neg a) := O.le_trans _ _ _ h1 na
      have m := O.mul_le_mul_right _ _ _ na na0
      rw [K.one_mul, CenterExp.neg_mul_neg] at m
      have := O.le_trans _ _ _ m h
      have := neg_le_neg K O _ _ this
      rw [neg_neg' K] at this; exact this
  · cases O.le_total a K.one with
    | inl h' => exact h'
    | inr h' =>
      have a0 : O.le K.zero a := O.le_trans _ _ _ h1 h'
      have m := O.mul_le_mul_right _ _ _ h' a0
      rw [K.one_mul] at m
      exact O.le_trans _ _ _ m h

/-- **Unit quaternions: −1 ≤ a ≤ 1.** -/
theorem unit_t (h1 : O.le K.zero K.one) (a b c d : R)
    (hu : K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)) = K.one) :
    O.le (K.neg K.one) a ∧ O.le a K.one := by
  apply sq_le_one K O h1
  rw [← hu]
  have r := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.mul a a)) (sq_nn K O b))
    (O.add_le_add _ _ _ _ (sq_nn K O c) (sq_nn K O d))
  rw [DetChain.add_zero', K.zero_add, DetChain.add_zero'] at r
  exact r

end QuatUnit

#print axioms QuatUnit.sq_le_one
#print axioms QuatUnit.unit_t
