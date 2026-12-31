/-
  lib/PascalLC.lean — T46 shared library (G1014–G1016): the Pascal step s(a)_k = a_{k-1} + a_k.

  Ordered commutative ring (YMChain.ORing):
    ps             ps a 0 = a 0, ps a (k+1) = a k + a (k+1)        (multiplication by 1 + t)
    pascal_tp2     a ≥ 0 log-concave ⇒ a_{k+1} (ps a)_k ≤ a_k (ps a)_{k+1}   (a, ps a is a TP2 pair)
    pascal_col     a ≥ 0 log-concave ⇒ a_k (ps (ps a))_k ≤ (ps a)_k²            (column log-concavity)
    add_ne_zero_nn 0 ≤ x, 0 ≤ y, x ≠ 0 ⇒ x + y ≠ 0
    pascal_pos_lc  a positive log-concave ⇒ ps a positive log-concave
  Generalises LibBinomTP2 / LibBinomColLC (a = row of Pascal's triangle). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BinomColLC
import lib.LCMore

namespace LibPascalLC
open DetChain LibRing YMChain LibBinomColLC LibLCMore

variable {R : Type} (K : CRing R) (O : ORing K)

def ps (a : Nat → R) : Nat → R
  | 0 => a 0
  | k + 1 => K.add (a k) (a (k + 1))

theorem congr_le {x x' y y' : R} (hx : x = x') (hy : y = y') (h : O.le x y) : O.le x' y' := by
  rw [← hx, ← hy]; exact h

theorem pascal_tp2 (a : Nat → R) (ha : ∀ k, O.le K.zero (a k))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, O.le (K.mul (a (k + 1)) (ps K a k)) (K.mul (a k) (ps K a (k + 1)))
  | 0 => by
    have h := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (ha 0) (ha 0)) (O.le_refl (K.mul (a 0) (a 1)))
    exact congr_le K O (by show K.add K.zero (K.mul (a 0) (a 1)) = K.mul (a 1) (a 0); lib_ring)
      (by show K.add (K.mul (a 0) (a 0)) (K.mul (a 0) (a 1)) = K.mul (a 0) (K.add (a 0) (a 1)); lib_ring) h
  | k + 1 => by
    have h := O.add_le_add _ _ _ _ (hla k) (O.le_refl (K.mul (a (k + 1)) (a (k + 2))))
    exact congr_le K O
      (by show K.add (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 2))) = K.mul (a (k + 2)) (K.add (a k) (a (k + 1))); lib_ring)
      (by show K.add (K.mul (a (k + 1)) (a (k + 1))) (K.mul (a (k + 1)) (a (k + 2))) = K.mul (a (k + 1)) (K.add (a (k + 1)) (a (k + 2))); lib_ring) h

theorem pascal_col (a : Nat → R) (ha : ∀ k, O.le K.zero (a k))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, O.le (K.mul (a k) (ps K (ps K a) k)) (K.mul (ps K a k) (ps K a k))
  | 0 => O.le_refl _
  | k + 1 => col_step K O (a k) (a (k + 1)) (ps K a k) (ps K a (k + 1)) rfl (pascal_tp2 K O a ha hla k)

theorem add_ne_zero_nn (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hx0 : x ≠ K.zero) : K.add x y ≠ K.zero := by
  intro e
  have h := O.add_le_add _ _ _ _ (O.le_refl x) hy
  rw [e, show K.add x K.zero = x by lib_ring] at h
  exact hx0 (O.le_antisymm _ _ h hx)

/-- **The Pascal step preserves positive log-concave sequences.** -/
theorem pascal_pos_lc (a : Nat → R) (hpos : ∀ n, Pos K O (a n))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    (∀ k, Pos K O (ps K a k)) ∧
      ∀ k, O.le (K.mul (ps K a k) (ps K a (k + 2))) (K.mul (ps K a (k + 1)) (ps K a (k + 1))) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero => exact hpos 0
    | succ k => exact ⟨congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ (hpos k).1 (hpos (k + 1)).1),
        add_ne_zero_nn K O _ _ (hpos k).1 (hpos (k + 1)).1 (hpos k).2⟩
  · cases k with
    | zero =>
      have n0 := O.mul_nonneg _ _ (hpos 0).1 (hpos 0).1
      have n1 := O.mul_nonneg _ _ (hpos 0).1 (hpos 1).1
      have x := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ n0 n1) (O.le_refl (K.mul (a 0) (a 1)))
      have h := O.add_le_add _ _ _ _ (hla 0) x
      exact congr_le K O
        (by show K.add (K.mul (a 0) (a 2)) (K.add (K.add K.zero K.zero) (K.mul (a 0) (a 1))) = K.mul (a 0) (K.add (a 1) (a 2)); lib_ring)
        (by show K.add (K.mul (a 1) (a 1)) (K.add (K.add (K.mul (a 0) (a 0)) (K.mul (a 0) (a 1))) (K.mul (a 0) (a 1)))
              = K.mul (K.add (a 0) (a 1)) (K.add (a 0) (a 1)); lib_ring) h
    | succ k =>
      have r := lc_ratio K O a hpos hla k (k + 2) (Nat.le_add_right k 2)
      have h := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (hla k) (hla (k + 1)))
        (O.add_le_add _ _ _ _ r (O.le_refl (K.mul (a (k + 1)) (a (k + 2)))))
      exact congr_le K O
        (by show K.add (K.add (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 3))))
                (K.add (K.mul (a k) (a (k + 3))) (K.mul (a (k + 1)) (a (k + 2))))
              = K.mul (K.add (a k) (a (k + 1))) (K.add (a (k + 2)) (a (k + 3))); lib_ring)
        (by show K.add (K.add (K.mul (a (k + 1)) (a (k + 1))) (K.mul (a (k + 2)) (a (k + 2))))
                (K.add (K.mul (a (k + 1)) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 2))))
              = K.mul (K.add (a (k + 1)) (a (k + 2))) (K.add (a (k + 1)) (a (k + 2))); lib_ring) h

end LibPascalLC

#print axioms LibPascalLC.pascal_tp2
#print axioms LibPascalLC.pascal_col
#print axioms LibPascalLC.add_ne_zero_nn
#print axioms LibPascalLC.pascal_pos_lc

#print axioms LibPascalLC.congr_le
