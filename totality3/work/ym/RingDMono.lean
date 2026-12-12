/-
  ym/RingDMono — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L2, bracketing tool): for a Horner polynomial
  RingD.evP with nonnegative coefficients,
      evP_nn    0 ≤ x  ⇒  0 ≤ evP x p
      evP_mono  0 ≤ x ≤ y  ⇒  evP x p ≤ evP y p
  and for a split p⁺ − p⁻ of a polynomial into two nonnegative parts, on x ∈ [x₀, x₁] with x₀ ≥ 0,
      evP_bracket   evP x₀ p⁺ − evP x₁ p⁻ ≤ evP x p⁺ − evP x p⁻
  (used to replace the atoms z, y of the pair tail by their closed-form bounds).
  Lean 4 core only, no axioms.
-/
import ym.RingD

namespace RingDMono

open DetChain YMChain

variable {R : Type} (K : CRing R) (O : ORing K)
variable {C : Type} (ev : C → R)

/-- every coefficient is nonnegative -/
def nnL : List C → Prop
  | [] => True
  | c :: r => O.le K.zero (ev c) ∧ nnL r

theorem evP_nn (x : R) (hx : O.le K.zero x) : ∀ p : List C, nnL K O ev p → O.le K.zero (RingD.evP K ev x p)
  | [], _ => O.le_refl _
  | c :: r, h => by
    have h0 : O.le K.zero (K.mul x (RingD.evP K ev x r)) := O.mul_nonneg _ _ hx (evP_nn x hx r h.2)
    have h1 := O.add_le_add _ _ _ _ h.1 h0
    rw [K.zero_add] at h1
    exact h1

theorem evP_mono (x y : R) (hx : O.le K.zero x) (hxy : O.le x y) :
    ∀ p : List C, nnL K O ev p → O.le (RingD.evP K ev x p) (RingD.evP K ev y p)
  | [], _ => O.le_refl _
  | c :: r, h => by
    have hA : O.le K.zero (RingD.evP K ev x r) := evP_nn K O ev x hx r h.2
    have hy : O.le K.zero y := O.le_trans _ _ _ hx hxy
    have hAB := evP_mono x y hx hxy r h.2
    have s1 : O.le (K.mul x (RingD.evP K ev x r)) (K.mul y (RingD.evP K ev x r)) :=
      O.mul_le_mul_right _ _ _ hxy hA
    have s2 : O.le (K.mul (RingD.evP K ev x r) y) (K.mul (RingD.evP K ev y r) y) :=
      O.mul_le_mul_right _ _ _ hAB hy
    rw [K.mul_comm (RingD.evP K ev x r) y, K.mul_comm (RingD.evP K ev y r) y] at s2
    exact O.add_le_add _ _ _ _ (O.le_refl (ev c)) (O.le_trans _ _ _ s1 s2)

theorem neg_le_neg (a b : R) (h : O.le a b) : O.le (K.neg b) (K.neg a) := by
  have h1 := O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.neg a) (K.neg b)))
  have e1 : K.add a (K.add (K.neg a) (K.neg b)) = K.neg b := by
    rw [← K.add_assoc, K.add_neg, K.zero_add]
  have e2 : K.add b (K.add (K.neg a) (K.neg b)) = K.neg a := by
    rw [K.add_comm (K.neg a) (K.neg b), ← K.add_assoc, K.add_neg, K.zero_add]
  rw [e1, e2] at h1
  exact h1

/-- **bracketing a split polynomial on an interval** -/
theorem evP_bracket (x₀ x x₁ : R) (h0 : O.le K.zero x₀) (hl : O.le x₀ x) (hu : O.le x x₁)
    (pp pm : List C) (hp : nnL K O ev pp) (hm : nnL K O ev pm) :
    O.le (K.add (RingD.evP K ev x₀ pp) (K.neg (RingD.evP K ev x₁ pm)))
      (K.add (RingD.evP K ev x pp) (K.neg (RingD.evP K ev x pm))) := by
  have hx : O.le K.zero x := O.le_trans _ _ _ h0 hl
  exact O.add_le_add _ _ _ _ (evP_mono K O ev x₀ x h0 hl pp hp)
    (neg_le_neg K O _ _ (evP_mono K O ev x x₁ hx hu pm hm))

end RingDMono

#print axioms RingDMono.evP_nn
#print axioms RingDMono.evP_mono
#print axioms RingDMono.neg_le_neg
#print axioms RingDMono.evP_bracket
