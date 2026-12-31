/-
  lib/G61R2Field.lean — T46 shared library (G1385): G61 r = 2 in the X-form over an ordered field (agent3's original request).

  ORing with an inverse (inv, mul_inv — agent3 ym/OField.OF fields), 1 ≠ 0, X ≥ 0, X_i ≠ 0 (i ≤ n+1) and
      (k+1)(k+3) X_(k+1)² ≥ (k+2)² X_k X_(k+2)   for all k      (i.e. A_k = X_k/(k+1) log-concave, division free)
  ⇒ (n+2)(n+4) (X⋆X)_n (X⋆X)_(n+2) ≤ (n+1)(n+5) (X⋆X)_(n+1)²     (S_n / C(n+3,3) log-concave).
  Proof: A_k := X_k · (k+1)⁻¹ satisfies the hypotheses of G61R2Adj.g61_r2_adj and (k+1)A_k = X_k.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Adj
import lib.NewtonK2

namespace LibG61R2Field
open DetChain LibRing YMChain LibPascalLC LibG61R2Main LibG61R2Lhs

variable {R : Type} (K : CRing R) (O : ORing K)

theorem nn_neg (a : R) (h : O.le a K.zero) : O.le K.zero (K.neg a) :=
  congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h (O.le_refl (K.neg a)))

theorem zero_le_one' : O.le K.zero K.one := by
  cases O.le_total K.zero K.one with
  | inl h => exact h
  | inr h =>
    have n := nn_neg K O K.one h
    exact congr_le K O rfl (by lib_ring) (O.mul_nonneg _ _ n n)

theorem inv_nn (h10 : K.one ≠ K.zero) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (c : R) (hc : O.le K.zero c) (hc0 : c ≠ K.zero) : O.le K.zero (inv c) := by
  cases O.le_total K.zero (inv c) with
  | inl h => exact h
  | inr h =>
    have n := O.mul_nonneg _ _ hc (nn_neg K O _ h)
    have e : K.mul c (K.neg (inv c)) = K.neg K.one := by
      rw [show K.mul c (K.neg (inv c)) = K.neg (K.mul c (inv c)) by lib_ring, hinv c hc0]
    rw [e] at n
    have one_le : O.le K.one K.zero := congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ n (O.le_refl K.one))
    exact absurd (O.le_antisymm _ _ one_le (zero_le_one' K O)) h10

/-- **G61 r = 2, X-form over an ordered field.** -/
theorem g61_r2_field (h10 : K.one ≠ K.zero) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (X : Nat → R) (n : Nat) (hnn : ∀ i, O.le K.zero (X i)) (hne : ∀ i, i ≤ n + 1 → X i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (K.mul (castN K (k + 2)) (castN K (k + 2))) (K.mul (X k) (X (k + 2))))
      (K.mul (K.mul (castN K (k + 1)) (castN K (k + 3))) (K.mul (X (k + 1)) (X (k + 1))))) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 4))) (K.mul (LibNewton.cv K X X n) (LibNewton.cv K X X (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 5))) (K.mul (LibNewton.cv K X X (n + 1)) (LibNewton.cv K X X (n + 1)))) := by
  have cne : ∀ k, castN K (k + 1) ≠ K.zero := fun k => LibNewtonK2.castN_succ_ne_zero K O h10 k
  have cnn : ∀ k, O.le K.zero (castN K k) := LibLCHeat.castN_nonneg K O
  let A : Nat → R := fun k => K.mul (X k) (inv (castN K (k + 1)))
  have ci : ∀ k, K.mul (castN K (k + 1)) (inv (castN K (k + 1))) = K.one := fun k => hinv _ (cne k)
  have iv : ∀ k, O.le K.zero (inv (castN K (k + 1))) := fun k => inv_nn K O h10 inv hinv _ (cnn _) (cne k)
  have hX : ∀ k, Xw K A k = X k := fun k => by
    show K.mul (castN K (k + 1)) (K.mul (X k) (inv (castN K (k + 1)))) = X k
    rw [show K.mul (castN K (k + 1)) (K.mul (X k) (inv (castN K (k + 1)))) = K.mul (X k) (K.mul (castN K (k + 1)) (inv (castN K (k + 1)))) by lib_ring, ci k]
    lib_ring
  have Annn : ∀ i, O.le K.zero (A i) := fun i => O.mul_nonneg _ _ (hnn i) (iv i)
  have Ane : ∀ i, i ≤ n + 1 → A i ≠ K.zero := fun i hi h => by
    have e : K.mul (A i) (castN K (i + 1)) = X i := by
      show K.mul (K.mul (X i) (inv (castN K (i + 1)))) (castN K (i + 1)) = X i
      rw [show K.mul (K.mul (X i) (inv (castN K (i + 1)))) (castN K (i + 1)) = K.mul (X i) (K.mul (castN K (i + 1)) (inv (castN K (i + 1)))) by lib_ring, ci i]
      lib_ring
    rw [h] at e
    exact hne i hi (e.symm.trans (by lib_ring))
  have Alc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))) := fun k => by
    have w : O.le K.zero (K.mul (K.mul (inv (castN K (k + 1))) (inv (castN K (k + 3))))
        (K.mul (inv (castN K (k + 2))) (inv (castN K (k + 2))))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (iv k) (iv (k + 2))) (O.mul_nonneg _ _ (iv (k + 1)) (iv (k + 1)))
    have m := O.mul_le_mul_right _ _ _ (hlc k) w
    have e1 : K.mul (castN K (k + 1)) (inv (castN K (k + 1))) = K.one := ci k
    have e2 : K.mul (castN K (k + 2)) (inv (castN K (k + 2))) = K.one := ci (k + 1)
    have e3 : K.mul (castN K (k + 3)) (inv (castN K (k + 3))) = K.one := ci (k + 2)
    have L : K.mul (K.mul (K.mul (castN K (k + 2)) (castN K (k + 2))) (K.mul (X k) (X (k + 2))))
          (K.mul (K.mul (inv (castN K (k + 1))) (inv (castN K (k + 3)))) (K.mul (inv (castN K (k + 2))) (inv (castN K (k + 2)))))
        = K.mul (K.mul (K.mul (castN K (k + 2)) (inv (castN K (k + 2)))) (K.mul (castN K (k + 2)) (inv (castN K (k + 2)))))
          (K.mul (K.mul (X k) (inv (castN K (k + 1)))) (K.mul (X (k + 2)) (inv (castN K (k + 3))))) := by
      lib_ring
    have Rr : K.mul (K.mul (K.mul (castN K (k + 1)) (castN K (k + 3))) (K.mul (X (k + 1)) (X (k + 1))))
          (K.mul (K.mul (inv (castN K (k + 1))) (inv (castN K (k + 3)))) (K.mul (inv (castN K (k + 2))) (inv (castN K (k + 2)))))
        = K.mul (K.mul (K.mul (castN K (k + 1)) (inv (castN K (k + 1)))) (K.mul (castN K (k + 3)) (inv (castN K (k + 3)))))
          (K.mul (K.mul (X (k + 1)) (inv (castN K (k + 2)))) (K.mul (X (k + 1)) (inv (castN K (k + 2))))) := by
      lib_ring
    rw [L, Rr, e1, e2, e3] at m
    show O.le (K.mul (K.mul (X k) (inv (castN K (k + 1)))) (K.mul (X (k + 2)) (inv (castN K (k + 3)))))
      (K.mul (K.mul (X (k + 1)) (inv (castN K (k + 2)))) (K.mul (X (k + 1)) (inv (castN K (k + 2)))))
    exact congr_le K O (by lib_ring) (by lib_ring) m
  have g := LibG61R2Adj.g61_r2_adj K O h10 A n Annn Ane Alc
  have hS : ∀ m, S K A m = LibNewton.cv K X X m := fun m => LibNewton.cv_ext K m _ _ _ _ hX hX
  rw [hS, hS, hS] at g
  exact g

end LibG61R2Field

#print axioms LibG61R2Field.inv_nn
#print axioms LibG61R2Field.g61_r2_field

#print axioms LibG61R2Field.nn_neg
#print axioms LibG61R2Field.zero_le_one'
