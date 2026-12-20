/-
  ym/VGoodNext — T45, W-pos single-ball route (W5, large L): the two single-decrease facts needed above the pair
  split, for consecutive L and L + 1:
      good_pair   L ≥ 50, 0 ≤ x, (L+2)²·x ≤ 3  ⇒  Good(1 − x, L) ∧ Good(1 − x, L + 1)
  ((L+1)²x ≤ (L+2)²x, then VGoodBig.good_big twice).  Lean 4 core only, no axioms.
-/
import ym.VGoodBig

namespace VGoodNext

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

/-- **Good at L and L + 1 for L ≥ 50 and (L+2)²x ≤ 3** -/
theorem good_pair (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L : Nat) (x : R) (hL : 50 ≤ L) (hx : O.le K.zero x)
    (hv : O.le (K.mul (cN K ((L + 1 + 1) * (L + 1 + 1))) x) (cN K 3)) :
    VPairAny.Good K O (K.add K.one (K.neg x)) L ∧ VPairAny.Good K O (K.add K.one (K.neg x)) (L + 1) := by
  have hm : (L + 1) * (L + 1) ≤ (L + 1 + 1) * (L + 1 + 1) := by
    rw [show (L + 1 + 1) * (L + 1 + 1) = (L + 1) * (L + 1) + (2 * L + 3) by lib_nat]
    exact Nat.le_add_right _ _
  have hv0 : O.le (K.mul (cN K ((L + 1) * (L + 1))) x) (cN K 3) :=
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (VQBig.cN_le K O h1 _ _ hm) hx) hv
  exact ⟨VGoodBig.good_big K O h1 h10 L x hL hx hv0,
    VGoodBig.good_big K O h1 h10 (L + 1) x (Nat.le_trans hL (Nat.le_succ L)) hx hv⟩

end VGoodNext

#print axioms VGoodNext.good_pair
