/-
  lib/LCProd.lean — T46 shared library (G1007–G1008): pointwise products of nonnegative log-concave sequences.

  Ordered commutative ring (YMChain.ORing):
    lc_mul_nonneg     w, x ≥ 0 log-concave ⇒ (w_n x_n) ≥ 0 log-concave   (no positivity needed)
    mul_ne_zero_nn    0 ≤ w, w ≠ 0, x ≠ 0 ⇒ w x ≠ 0
    binom_weight_lc   1 ≠ 0, y > 0, a ≥ 0 log-concave ⇒ k ↦ C(n,k) y^k a_k is ≥ 0, log-concave,
                      zero for k > n, nonzero for k ≤ n with a_k ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCBinom

namespace LibLCProd
open DetChain LibRing LibSum LibSemi LibNewton YMChain LibLCSpread LibLCConv LibLCHeat LibLCBinom

variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Pointwise product of nonnegative log-concave sequences is log-concave.** -/
theorem lc_mul_nonneg (w x : Nat → R)
    (hw : ∀ n, O.le K.zero (w n)) (hlw : ∀ n, O.le (K.mul (w n) (w (n + 2))) (K.mul (w (n + 1)) (w (n + 1))))
    (hx : ∀ n, O.le K.zero (x n)) (hlx : ∀ n, O.le (K.mul (x n) (x (n + 2))) (K.mul (x (n + 1)) (x (n + 1)))) :
    (∀ n, O.le K.zero (K.mul (w n) (x n))) ∧
      ∀ n, O.le (K.mul (K.mul (w n) (x n)) (K.mul (w (n + 2)) (x (n + 2)))) (K.mul (K.mul (w (n + 1)) (x (n + 1))) (K.mul (w (n + 1)) (x (n + 1)))) := by
  refine ⟨fun n => O.mul_nonneg _ _ (hw n) (hx n), fun n => ?_⟩
  have h := mul_le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ (hw _) (hw _)) (hlw n) (O.mul_nonneg _ _ (hx _) (hx _)) (hlx n)
  rw [show K.mul (K.mul (w n) (x n)) (K.mul (w (n + 2)) (x (n + 2))) = K.mul (K.mul (w n) (w (n + 2))) (K.mul (x n) (x (n + 2))) by lib_ring,
    show K.mul (K.mul (w (n + 1)) (x (n + 1))) (K.mul (w (n + 1)) (x (n + 1))) = K.mul (K.mul (w (n + 1)) (w (n + 1))) (K.mul (x (n + 1)) (x (n + 1))) by lib_ring]
  exact h

theorem mul_ne_zero_nn (w x : R) (hw : O.le K.zero w) (hw0 : w ≠ K.zero) (hx0 : x ≠ K.zero) : K.mul w x ≠ K.zero :=
  fun h => hx0 (O.pos_mul_eq_zero _ _ hw hw0 h)

/-- **Binomial weights preserve log-concavity**: k ↦ C(n,k) y^k a_k. -/
theorem binom_weight_lc (h10 : K.one ≠ K.zero) (y : R) (hy : Pos K O y) (n : Nat) (a : Nat → R)
    (ha : ∀ k, O.le K.zero (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    (∀ k, O.le K.zero (K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k))) ∧
    (∀ k, n < k → K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k) = K.zero) ∧
    (∀ k, k ≤ n → a k ≠ K.zero → K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k) ≠ K.zero) ∧
    ∀ k, O.le (K.mul (K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k))
        (K.mul (K.mul (castN K (LibBinom.C n (k + 2))) (pw K y (k + 2))) (a (k + 2))))
      (K.mul (K.mul (K.mul (castN K (LibBinom.C n (k + 1))) (pw K y (k + 1))) (a (k + 1)))
        (K.mul (K.mul (castN K (LibBinom.C n (k + 1))) (pw K y (k + 1))) (a (k + 1)))) := by
  have b := binom_row_lc K O h10 y hy n
  have p := lc_mul_nonneg K O (fun k => K.mul (castN K (LibBinom.C n k)) (pw K y k)) a b.1 b.2.2.2 ha hla
  refine ⟨p.1, fun k hk => ?_, fun k hk hak => mul_ne_zero_nn K O _ _ (b.1 k) (b.2.1 k hk) hak, p.2⟩
  show K.mul (K.mul (castN K (LibBinom.C n k)) (pw K y k)) (a k) = K.zero
  rw [b.2.2.1 k hk]; lib_ring

end LibLCProd

#print axioms LibLCProd.lc_mul_nonneg
#print axioms LibLCProd.mul_ne_zero_nn
#print axioms LibLCProd.binom_weight_lc
