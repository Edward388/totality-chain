/-
  ym/PairNCover — T45, G78m 6f-A′-2c (first step): for n ≥ 1 the partial sums of the σ-grouped pairs
  (σ = n + 2 + 2m, m < J) stop decreasing once 5x^{4J+1} ≤ 2, and 1 ≤ Q(1 − x) already gives 5x^{4Q+1} ≤ 2.
  So for 0 ≤ x < 1 the n-th monotonicity sum is eventually ≥ 0 as soon as the finite head Σ_{m<Q} pair ≥ 0.
    sumE / sumO      Σ_{m<J} pairE k m x,  Σ_{m<J} pairO k m x
    decay            0 ≤ x ≤ 1, 1 ≤ Q(1 − x) ⇒ 5x^{4Q+1} ≤ 2       (N0Box.pw_inv)
    sumE_step/sumO_step   5x^{4M+1} ≤ 2 ⇒ sum(M) ≤ sum(M + d)     (PairN.pair*_tail)
    sumE_small/sumO_small 10x ≤ 7 ⇒ 0 ≤ sum(J) for all J            (PairN.pair*_small)
    sumE_eventually/sumO_eventually   1 ≤ Q(1 − x), 0 ≤ sum(Q) ⇒ ∀ d, 0 ≤ sum(Q + d)
  Lean 4 core only, no axioms.
-/
import ym.PairN
import ym.N0Box
import ym.SmallQ

namespace PairNCover

open YMChain LinkIntegral SU2Char PairN

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def sumE (k : Nat) (x : R) : Nat → R
  | 0 => K.zero
  | J + 1 => K.add (sumE k x J) (pairE K k J x)

def sumO (k : Nat) (x : R) : Nat → R
  | 0 => K.zero
  | J + 1 => K.add (sumO k x J) (pairO K k J x)

theorem decay (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (Q : Nat)
    (hQ : O.le K.one (K.mul (cN K Q) (K.add K.one (K.neg x)))) :
    O.le (K.mul (cN K 5) (pwR K x (4 * Q + 1))) (cN K 2) := by
  have hu : O.le K.zero (K.add K.one (K.neg x)) := AltSum.le_sub K O _ _ hx1
  have pi := N0Box.pw_inv K O h1 x hx0 hx1 (4 * Q + 1)
  have a1 := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 (4 * Q) (4 * Q + 1) (Nat.le_succ _)) hu
  have a2 : O.le (cN K 4) (K.mul (cN K (4 * Q)) (K.add K.one (K.neg x))) := by
    have m := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 4) hQ
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
    · generalize cN K 4 = c; lib_ring
    · rw [SU2CharExp.cN_mul K 4 Q]
      generalize cN K 4 = c; generalize cN K Q = q; lib_ring
  have a3 : O.le (cN K 5) (K.add K.one (K.mul (cN K (4 * Q + 1)) (K.add K.one (K.neg x)))) :=
    O.add_le_add _ _ _ _ (O.le_refl K.one) (O.le_trans _ _ _ a2 a1)
  have pn := ThetaDup5.pw_nn K O x hx0 h1 (4 * Q + 1)
  have a4 := N0CellC.mul_le_l K O _ _ _ pn a3
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ a4
    (O.le_trans _ _ _ pi (N0CellD.one_le_cN K O h1 2 (by decide))))

theorem sumE_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (k M : Nat) (hy : O.le (K.mul (cN K 5) (pwR K x (4 * M + 1))) (cN K 2)) :
    ∀ d, O.le (sumE K k x M) (sumE K k x (M + d))
  | 0 => O.le_refl _
  | d + 1 => by
    have ih := sumE_step h1 h10 x hx0 hx1 k M hy d
    have hp : O.le (pwR K x (4 * (M + d) + 1)) (pwR K x (4 * M + 1)) := by
      rw [show 4 * (M + d) + 1 = 4 * M + 1 + 4 * d by lib_nat]
      exact SmallQ.pw_anti K O h1 x hx0 hx1 _ _
    have hy' := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 5) hp) hy
    have hq := pairE_tail K O h1 h10 x hx0 hx1 k (M + d) hy'
    have := O.add_le_add _ _ _ _ ih hq
    rw [DetChain.add_zero' K] at this
    exact this

theorem sumO_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (k M : Nat) (hy : O.le (K.mul (cN K 5) (pwR K x (4 * M + 1))) (cN K 2)) :
    ∀ d, O.le (sumO K k x M) (sumO K k x (M + d))
  | 0 => O.le_refl _
  | d + 1 => by
    have ih := sumO_step h1 h10 x hx0 hx1 k M hy d
    have hp : O.le (pwR K x (4 * (M + d) + 1)) (pwR K x (4 * M + 1)) := by
      rw [show 4 * (M + d) + 1 = 4 * M + 1 + 4 * d by lib_nat]
      exact SmallQ.pw_anti K O h1 x hx0 hx1 _ _
    have hy' := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 5) hp) hy
    have hq := pairO_tail K O h1 h10 x hx0 hx1 k (M + d) hy'
    have := O.add_le_add _ _ _ _ ih hq
    rw [DetChain.add_zero' K] at this
    exact this

theorem sumE_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h7 : O.le (K.mul (cN K 10) x) (cN K 7)) (k : Nat) : ∀ J, O.le K.zero (sumE K k x J)
  | 0 => O.le_refl _
  | J + 1 => by
    have := O.add_le_add _ _ _ _ (sumE_small h1 h10 x hx0 h7 k J) (pairE_small K O h1 h10 x hx0 h7 k J)
    rw [K.zero_add] at this
    exact this

theorem sumO_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h7 : O.le (K.mul (cN K 10) x) (cN K 7)) (k : Nat) : ∀ J, O.le K.zero (sumO K k x J)
  | 0 => O.le_refl _
  | J + 1 => by
    have := O.add_le_add _ _ _ _ (sumO_small h1 h10 x hx0 h7 k J) (pairO_small K O h1 h10 x hx0 h7 k J)
    rw [K.zero_add] at this
    exact this

/-- **6f-A′-2c (even n = 2k)**: 1 ≤ Q(1 − x) and a nonnegative head Σ_{m<Q} ⇒ all later partial sums ≥ 0 -/
theorem sumE_eventually (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (k Q : Nat) (hQ : O.le K.one (K.mul (cN K Q) (K.add K.one (K.neg x))))
    (hb : O.le K.zero (sumE K k x Q)) : ∀ d, O.le K.zero (sumE K k x (Q + d)) := fun d =>
  O.le_trans _ _ _ hb (sumE_step K O h1 h10 x hx0 hx1 k Q (decay K O h1 x hx0 hx1 Q hQ) d)

/-- **6f-A′-2c (odd n = 2k + 1)**: 1 ≤ Q(1 − x) and a nonnegative head Σ_{m<Q} ⇒ all later partial sums ≥ 0 -/
theorem sumO_eventually (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (k Q : Nat) (hQ : O.le K.one (K.mul (cN K Q) (K.add K.one (K.neg x))))
    (hb : O.le K.zero (sumO K k x Q)) : ∀ d, O.le K.zero (sumO K k x (Q + d)) := fun d =>
  O.le_trans _ _ _ hb (sumO_step K O h1 h10 x hx0 hx1 k Q (decay K O h1 x hx0 hx1 Q hQ) d)

end PairNCover

#print axioms PairNCover.decay
#print axioms PairNCover.sumE_step
#print axioms PairNCover.sumO_step
#print axioms PairNCover.sumE_small
#print axioms PairNCover.sumO_small
#print axioms PairNCover.sumE_eventually
#print axioms PairNCover.sumO_eventually
