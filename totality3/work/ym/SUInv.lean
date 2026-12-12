/-
  ym/SUInv — T45, G35b-2 (step D2l): over an ordered field, a complex pair with positive real part is invertible, and
  1 + b + b² > 0 for every b (4(1 + b + b²) = (2b + 1)² + 3); hence (cN j + b₁ + 1 + b₁², b₂) is invertible.
  Lean 4 core only, no axioms.
-/
import ym.SReal
import ym.IdThmR

namespace SUInv

open YMChain CxPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem sq_nn (x : R) : O.le K.zero (K.mul x x) := by
  cases O.le_total K.zero x with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have hn : O.le K.zero (K.neg x) := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x)); rw [K.add_neg, K.zero_add] at this; exact this
    have := O.mul_nonneg _ _ hn hn
    rw [show K.mul (K.neg x) (K.neg x) = K.mul x x by lib_ring] at this; exact this

theorem cx_inv (F : OField.OF K O) (z : CxPair.Cx R) (hx0 : O.le K.zero z.1) (hx : z.1 ≠ K.zero) :
    ∃ w, cmul K z w = (K.one, K.zero) := by
  let N := K.add (K.mul z.1 z.1) (K.mul z.2 z.2)
  have hN0 : O.le K.zero N := by
    have := O.add_le_add _ _ _ _ (sq_nn K O z.1) (sq_nn K O z.2); rw [K.zero_add] at this; exact this
  have hN : N ≠ K.zero := by
    intro e
    have h1 : O.le (K.mul z.1 z.1) K.zero := by
      have := O.add_le_add _ _ _ _ (O.le_refl (K.mul z.1 z.1)) (sq_nn K O z.2)
      rw [DetChain.add_zero'] at this
      exact O.le_trans _ _ _ this (by show O.le N K.zero; rw [e]; exact O.le_refl _)
    have h2 : K.mul z.1 z.1 = K.zero := O.le_antisymm _ _ h1 (sq_nn K O z.1)
    exact hx (O.pos_mul_eq_zero _ _ hx0 hx h2)
  refine ⟨(K.mul z.1 (F.inv N), K.neg (K.mul z.2 (F.inv N))), ?_⟩
  have hi := F.mul_inv N hN
  dsimp only [cmul]
  congr 1
  · have : K.add (K.mul z.1 (K.mul z.1 (F.inv N))) (K.neg (K.mul z.2 (K.neg (K.mul z.2 (F.inv N))))) = K.mul N (F.inv N) := by
      show _ = K.mul (K.add (K.mul z.1 z.1) (K.mul z.2 z.2)) (F.inv N); lib_ring
    rw [this, hi]
  · lib_ring

theorem quad_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b : R) :
    O.le K.zero (K.add K.one (K.add b (K.mul b b))) ∧ K.add K.one (K.add b (K.mul b b)) ≠ K.zero := by
  let four := SU2Char.cN K 4
  have f0 : O.le K.zero four := SU2CharExp.cN_nn K O h1 4
  have f1 : four ≠ K.zero := IdThmR.cN_pos K O h1 h10 3
  have e4 : K.mul (K.add K.one (K.add b (K.mul b b))) four = K.add (K.mul (K.add (K.add b b) K.one) (K.add (K.add b b) K.one)) (SU2Char.cN K 3) := by
    show K.mul (K.add K.one (K.add b (K.mul b b))) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))
      = K.add _ (K.add K.one (K.add K.one (K.add K.one K.zero))); lib_ring
  have three0 : O.le K.zero (SU2Char.cN K 3) := SU2CharExp.cN_nn K O h1 3
  have s := sq_nn K O (K.add (K.add b b) K.one)
  have p : O.le K.zero (K.mul (K.add K.one (K.add b (K.mul b b))) four) := by
    rw [e4]; have := O.add_le_add _ _ _ _ s three0; rw [K.zero_add] at this; exact this
  refine ⟨O.pos_cancel _ _ four f0 f1 (by rw [show K.mul K.zero four = K.zero by lib_ring]; exact p), fun e => ?_⟩
  have : O.le (SU2Char.cN K 3) K.zero := by
    have := O.add_le_add _ _ _ _ s (O.le_refl (SU2Char.cN K 3))
    rw [K.zero_add, ← e4] at this
    show O.le _ K.zero
    have z : K.mul (K.add K.one (K.add b (K.mul b b))) four = K.zero := by show K.mul (K.add K.one (K.add b (K.mul b b))) four = K.zero; rw [e]; lib_ring
    rw [z] at this; exact this
  exact IdThmR.cN_pos K O h1 h10 2 (O.le_antisymm _ _ this three0)

end SUInv

#print axioms SUInv.cx_inv
#print axioms SUInv.quad_pos
