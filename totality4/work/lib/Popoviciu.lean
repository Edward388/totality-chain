/-
  lib/Popoviciu.lean — T46 shared library: Popoviciu's variance inequality.

    pop_pt     m ≤ x ≤ M:  x² + mM ≤ (M + m) x
    pop_sum    m ≤ x_i ≤ M:  p_2 + n m M ≤ (M + m) p_1
    popoviciu  m ≤ x_i ≤ M:  4 · Σ_{i<j}(x_i − x_j)² ≤ n² (M − m)²      (variance ≤ (M − m)²/4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumVarLe
import lib.PsumPowMean

namespace LibPopoviciu
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pop_pt (m M x : R) (h1 : O.le m x) (h2 : O.le x M) :
    O.le (K.add (K.mul x x) (K.mul m M)) (K.mul (K.add M m) x) := by
  have hd := O.mul_nonneg _ _ (LibChebPow.sub_nn K O h1) (LibChebPow.sub_nn K O h2)
  exact congr_le K O (by lib_ring) (by unfold sub; lib_ring)
    (O.add_le_add _ _ _ _ hd (O.le_refl (K.add (K.mul x x) (K.mul m M))))

theorem pop_sum (m M : R) : ∀ l : List R, (∀ x, List.Mem x l → O.le m x ∧ O.le x M) →
    O.le (K.add (psum K l 2) (K.mul (castN K l.length) (K.mul m M))) (K.mul (K.add M m) (psum K l 1))
  | [], _ => by
    show O.le (K.add K.zero (K.mul K.zero (K.mul m M))) (K.mul (K.add M m) K.zero)
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl K.zero)
  | a :: l, h => by
    have ha := h a (List.Mem.head l)
    have h1 := pop_pt K O m M a ha.1 ha.2
    have h2 := pop_sum m M l (fun x hm => h x (List.Mem.tail a hm))
    show O.le (K.add (K.add (K.mul (K.mul K.one a) a) (psum K l 2)) (K.mul (K.add K.one (castN K l.length)) (K.mul m M)))
      (K.mul (K.add M m) (K.add (K.mul K.one a) (psum K l 1)))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 h2)

theorem popoviciu (m M : R) (l : List R) (h : ∀ x, List.Mem x l → O.le m x ∧ O.le x M) :
    O.le (K.mul (castN K 4) (pairSq K l))
      (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul (sub K M m) (sub K M m))) := by
  have hv : pairSq K l = K.add (K.mul (castN K l.length) (psum K l 2)) (K.neg (K.mul (psum K l 1) (psum K l 1))) := by
    rw [psum_var K l]; lib_ring
  have hc := O.mul_nonneg _ _ (LibPsumPowMean.castN_nn K O 4) (LibPsumPowMean.castN_nn K O l.length)
  have h2 := O.mul_le_mul_right _ _ _ (pop_sum K O m M l h) hc
  have hs := LibPsumCS.sq_nn_ K O
    (K.add (K.add (psum K l 1) (psum K l 1)) (K.neg (K.mul (castN K l.length) (K.add M m))))
  have h4 : castN K 4 = K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) := rfl
  rw [hv]
  rw [h4] at h2 ⊢
  have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h2 hs)
    (O.le_refl (K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))
        (K.add (K.mul (castN K l.length) (psum K l 2)) (K.neg (K.mul (psum K l 1) (psum K l 1)))))
      (K.neg (K.mul (K.add (psum K l 2) (K.mul (castN K l.length) (K.mul m M)))
        (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (castN K l.length))))))
  exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) h3

end LibPopoviciu

#print axioms LibPopoviciu.pop_pt
#print axioms LibPopoviciu.pop_sum
#print axioms LibPopoviciu.popoviciu
