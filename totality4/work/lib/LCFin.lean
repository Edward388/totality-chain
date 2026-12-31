/-
  lib/LCFin.lean — T46 shared library (G998–G999): log-concave sequences with finite support.

  Ordered commutative ring (YMChain.ORing); a ≥ 0, a_n ≠ 0 for n ≤ M, a_n = 0 for n > M, a_n a_{n+2} ≤ a_{n+1}²:
    lc_spread_fin       a_x a_{x+d+2} ≤ a_{x+1} a_{x+d+1}
    lc_inner_fin        a_x a_{x+t+t+w} ≤ a_{x+t} a_{x+t+w}
    conv_logconcave_fin the convolution of two such sequences is log-concave
  (agent3 T45 G44: the coefficient sequences there have finite length.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCConv

namespace LibLCFin
open DetChain LibRing LibSum LibSemi LibNewton YMChain LibCauchyBinet2 LibToeplitzLC LibLCSpread LibLCConv LibMacMahon

variable {R : Type} (K : CRing R) (O : ORing K)

section Spread
variable (a : Nat → R) (M : Nat) (hnn : ∀ n, O.le K.zero (a n)) (hpm : ∀ n, n ≤ M → a n ≠ K.zero)
  (hz : ∀ n, M < n → a n = K.zero) (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))

include hnn hpm hz hlc in
theorem lc_spread_fin (x : Nat) : ∀ d, O.le (K.mul (a x) (a (x + d + 2))) (K.mul (a (x + 1)) (a (x + d + 1)))
  | 0 => hlc x
  | d + 1 => by
    cases Nat.lt_or_ge M (x + d + 1 + 2) with
    | inl hM =>
      rw [show x + (d + 1) + 2 = x + d + 1 + 2 by lib_nat, hz _ hM, show K.mul (a x) K.zero = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (hnn _) (hnn _)
    | inr hM =>
      have ih := lc_spread_fin x d
      have l := hlc (x + d + 1)
      have p1 : O.le K.zero (K.mul (a x) (a (x + d + 2))) := O.mul_nonneg _ _ (hnn _) (hnn _)
      have p2 : O.le K.zero (K.mul (a (x + d + 1)) (a (x + d + 1 + 2))) := O.mul_nonneg _ _ (hnn _) (hnn _)
      have hm := mul_le_mul2 K O _ _ _ _ p1 ih p2 l
      have hc0 : O.le K.zero (K.mul (a (x + d + 1)) (a (x + d + 2))) := O.mul_nonneg _ _ (hnn _) (hnn _)
      have h1 : x + d + 1 ≤ M := Nat.le_trans (Nat.le_add_right _ 2) hM
      have h2 : x + d + 2 ≤ M := Nat.le_trans (Nat.le_add_right _ 1) hM
      have hcne : K.mul (a (x + d + 1)) (a (x + d + 2)) ≠ K.zero := by
        intro h
        exact hpm _ h2 (O.pos_mul_eq_zero _ _ (hnn _) (hpm _ h1) h)
      apply O.pos_cancel _ _ _ hc0 hcne
      have e1 : K.mul (K.mul (a x) (a (x + (d + 1) + 2))) (K.mul (a (x + d + 1)) (a (x + d + 2)))
          = K.mul (K.mul (a x) (a (x + d + 2))) (K.mul (a (x + d + 1)) (a (x + d + 1 + 2))) := by
        rw [show x + (d + 1) + 2 = x + d + 1 + 2 by lib_nat]; lib_ring
      have e2 : K.mul (K.mul (a (x + 1)) (a (x + (d + 1) + 1))) (K.mul (a (x + d + 1)) (a (x + d + 2)))
          = K.mul (K.mul (a (x + 1)) (a (x + d + 1))) (K.mul (a (x + d + 1 + 1)) (a (x + d + 1 + 1))) := by
        rw [show x + (d + 1) + 1 = x + d + 2 by lib_nat, show x + d + 1 + 1 = x + d + 2 by lib_nat]; lib_ring
      rw [e1, e2]; exact hm

include hnn hpm hz hlc in
theorem lc_inner_fin (x : Nat) : ∀ t w, O.le (K.mul (a x) (a (x + t + t + w))) (K.mul (a (x + t)) (a (x + t + w)))
  | 0, w => by rw [show x + 0 + 0 + w = x + 0 + w by lib_nat]; exact O.le_refl _
  | t + 1, w => by
    have ih := lc_inner_fin x t (w + 2)
    have st := lc_spread_fin K O a M hnn hpm hz hlc (x + t) w
    rw [show x + t + t + (w + 2) = x + (t + 1) + (t + 1) + w by lib_nat, show x + t + (w + 2) = x + t + w + 2 by lib_nat] at ih
    rw [show x + (t + 1) = x + t + 1 by lib_nat, show x + t + 1 + w = x + t + w + 1 by lib_nat]
    exact O.le_trans _ _ _ ih st

end Spread

section Minors
variable (a : Nat → R) (hnn : ∀ n, O.le K.zero (a n))
  (hin : ∀ x t w, O.le (K.mul (a x) (a (x + t + t + w))) (K.mul (a (x + t)) (a (x + t + w))))

include hnn in
theorem tz_nonneg' (r j : Nat) : O.le K.zero (tz K a r j) := by
  unfold tz
  cases decide (j ≤ r) with
  | true => exact hnn _
  | false => exact O.le_refl _

include hnn hin in
theorem minor_rows' (k j j' : Nat) (hj : j < j') :
    O.le K.zero (det2A K (tz K a) (k + 1) (k + 2) j j') := by
  unfold det2A
  apply sub_nonneg_of_le K O
  cases Nat.lt_or_ge (k + 1) j' with
  | inl h =>
    rw [tz_zero K a (k + 1) j' h, show K.mul K.zero (tz K a (k + 2) j) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (tz_nonneg' K O a hnn _ _) (tz_nonneg' K O a hnn _ _)
  | inr h =>
    obtain ⟨x, hx⟩ := exists_add h
    obtain ⟨p, hp⟩ := exists_add (Nat.succ_le_of_lt hj)
    rw [tz_eval K a (k + 1) j (x + p + 1) (by rw [hx, hp]; lib_nat), tz_eval K a (k + 2) j' (x + 1) (by rw [show k + 2 = k + 1 + 1 by lib_nat, hx]; lib_nat),
      tz_eval K a (k + 1) j' x hx, tz_eval K a (k + 2) j (x + p + 2) (by rw [show k + 2 = k + 1 + 1 by lib_nat, hx, hp]; lib_nat)]
    have h2 := hin x 1 p
    rw [show x + 1 + 1 + p = x + p + 2 by lib_nat, show x + 1 + p = x + p + 1 by lib_nat] at h2
    rw [show K.mul (a (x + p + 1)) (a (x + 1)) = K.mul (a (x + 1)) (a (x + p + 1)) by lib_ring]
    exact h2

include hnn hin in
theorem minor_cols' (j j' : Nat) (hj : j < j') :
    O.le K.zero (det2B K (tz K a) j j' 0 1) := by
  unfold det2B
  apply sub_nonneg_of_le K O
  cases j with
  | zero =>
    rw [tz_zero K a 0 1 (Nat.zero_lt_one), show K.mul K.zero (tz K a j' 0) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (tz_nonneg' K O a hnn _ _) (tz_nonneg' K O a hnn _ _)
  | succ x =>
    obtain ⟨p, hp⟩ := exists_add (Nat.succ_le_of_lt hj)
    rw [tz_eval K a (x + 1) 0 (x + 1) (by lib_nat), tz_eval K a j' 1 (x + p + 1) (by rw [hp]; lib_nat),
      tz_eval K a (x + 1) 1 x (by lib_nat), tz_eval K a j' 0 (x + p + 2) (by rw [hp]; lib_nat)]
    have h2 := hin x 1 p
    rw [show x + 1 + 1 + p = x + p + 2 by lib_nat, show x + 1 + p = x + p + 1 by lib_nat] at h2
    exact h2

end Minors

/-- **Convolution of finitely supported positive log-concave sequences is log-concave.** -/
theorem conv_logconcave_fin (a b : Nat → R) (M N : Nat)
    (ha : ∀ n, O.le K.zero (a n)) (hpa : ∀ n, n ≤ M → a n ≠ K.zero) (hza : ∀ n, M < n → a n = K.zero)
    (hla : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))
    (hb : ∀ n, O.le K.zero (b n)) (hpb : ∀ n, n ≤ N → b n ≠ K.zero) (hzb : ∀ n, N < n → b n = K.zero)
    (hlb : ∀ n, O.le (K.mul (b n) (b (n + 2))) (K.mul (b (n + 1)) (b (n + 1)))) (k : Nat) :
    O.le (K.mul (cv K b a k) (cv K b a (k + 2))) (K.mul (cv K b a (k + 1)) (cv K b a (k + 1))) := by
  apply le_of_sub_nonneg K O
  rw [conv_lc K a b k 0]
  apply sum_nonneg K O; intro j _
  apply sum_nonneg K O; intro j' _
  unfold lt
  cases Nat.lt_or_ge j j' with
  | inl h =>
    rw [decide_eq_true h]
    show O.le K.zero (K.mul K.one _)
    rw [show ∀ z : R, K.mul K.one z = z from fun z => by lib_ring]
    exact O.mul_nonneg _ _ (minor_rows' K O a ha (lc_inner_fin K O a M ha hpa hza hla) k j j' h)
      (minor_cols' K O b hb (lc_inner_fin K O b N hb hpb hzb hlb) j j' h)
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show O.le K.zero (K.mul K.zero _)
    rw [show ∀ z : R, K.mul K.zero z = K.zero from fun z => by lib_ring]
    exact O.le_refl _

end LibLCFin

#print axioms LibLCFin.lc_spread_fin
#print axioms LibLCFin.lc_inner_fin
#print axioms LibLCFin.conv_logconcave_fin

#print axioms LibLCFin.tz_nonneg'
#print axioms LibLCFin.minor_rows'
#print axioms LibLCFin.minor_cols'
