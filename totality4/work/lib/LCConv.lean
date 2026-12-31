/-
  lib/LCConv.lean — T46 shared library (G980–G981): the convolution of positive log-concave sequences is log-concave.

  Ordered commutative ring (YMChain.ORing); a, b with a_n, b_n > 0 and a_n a_{n+2} ≤ a_{n+1}² (same for b):
    tz_nonneg        Toeplitz entries are ≥ 0
    tz_minor         i < i′, j < j′ ⇒ 0 ≤ tz a i j · tz a i′ j′ − tz a i j′ · tz a i′ j      (TP2)
    conv_logconcave  c = b ⋆ a:  c_k c_{k+2} ≤ c_{k+1}²
  (LibToeplitzLC.conv_lc + LibLCSpread.lc_inner.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ToeplitzLC
import lib.LCSpread

namespace LibLCConv
open DetChain LibRing LibSum LibSemi LibNewton YMChain LibCauchyBinet2 LibToeplitzLC LibLCSpread LibMacMahon

variable {R : Type} (K : CRing R) (O : ORing K)

theorem le_of_sub_nonneg (X Y : R) (h : O.le K.zero (sub K X Y)) : O.le Y X := by
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl Y)
  rw [show K.add K.zero Y = Y by lib_ring, show K.add (sub K X Y) Y = X by unfold sub; lib_ring] at h2
  exact h2

theorem sub_nonneg_of_le (X Y : R) (h : O.le Y X) : O.le K.zero (sub K X Y) := by
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg Y))
  rw [show K.add Y (K.neg Y) = K.zero by lib_ring] at h2
  exact h2

theorem sum_nonneg {A : Type} (f : A → R) : ∀ l : List A, (∀ x, x ∈ l → O.le K.zero (f x)) → O.le K.zero (sum (toSemi K) f l)
  | [], _ => O.le_refl _
  | x :: l, h => by
    have h2 := O.add_le_add _ _ _ _ (h x (List.Mem.head l)) (sum_nonneg f l (fun y hy => h y (List.Mem.tail x hy)))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h2
    exact h2

variable (a : Nat → R) (hpos : ∀ n, Pos K O (a n)) (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))

include hpos in
theorem tz_nonneg (r j : Nat) : O.le K.zero (tz K a r j) := by
  unfold tz
  cases decide (j ≤ r) with
  | true => exact (hpos _).1
  | false => exact O.le_refl _

theorem tz_eval (f : Nat → R) (r j m : Nat) (h : r = j + m) : tz K f r j = f m := by
  unfold tz; rw [h, decide_eq_true (Nat.le_add_right j m), sub_left']; rfl

theorem tz_zero (f : Nat → R) (r j : Nat) (h : r < j) : tz K f r j = K.zero := by
  unfold tz; rw [decide_eq_false (Nat.not_le_of_gt h)]; rfl

include hpos hlc in
/-- Minor with consecutive rows (k+1, k+2) and columns j < j′. -/
theorem minor_rows (k j j' : Nat) (hj : j < j') :
    O.le K.zero (det2A K (tz K a) (k + 1) (k + 2) j j') := by
  unfold det2A
  apply sub_nonneg_of_le K O
  cases Nat.lt_or_ge (k + 1) j' with
  | inl h =>
    rw [tz_zero K a (k + 1) j' h, show K.mul K.zero (tz K a (k + 2) j) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (tz_nonneg K O a hpos _ _) (tz_nonneg K O a hpos _ _)
  | inr h =>
    obtain ⟨x, hx⟩ := exists_add h
    obtain ⟨p, hp⟩ := exists_add (Nat.succ_le_of_lt hj)
    rw [tz_eval K a (k + 1) j (x + p + 1) (by rw [hx, hp]; lib_nat), tz_eval K a (k + 2) j' (x + 1) (by rw [show k + 2 = k + 1 + 1 by lib_nat, hx]; lib_nat),
      tz_eval K a (k + 1) j' x hx, tz_eval K a (k + 2) j (x + p + 2) (by rw [show k + 2 = k + 1 + 1 by lib_nat, hx, hp]; lib_nat)]
    have h2 := lc_inner K O a hpos hlc x 1 p
    rw [show x + 1 + 1 + p = x + p + 2 by lib_nat, show x + 1 + p = x + p + 1 by lib_nat] at h2
    rw [show K.mul (a (x + p + 1)) (a (x + 1)) = K.mul (a (x + 1)) (a (x + p + 1)) by lib_ring]
    exact h2

include hpos hlc in
/-- Minor with rows j < j′ and consecutive columns (0, 1). -/
theorem minor_cols (j j' : Nat) (hj : j < j') :
    O.le K.zero (det2B K (tz K a) j j' 0 1) := by
  unfold det2B
  apply sub_nonneg_of_le K O
  cases j with
  | zero =>
    rw [tz_zero K a 0 1 (Nat.zero_lt_one), show K.mul K.zero (tz K a j' 0) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (tz_nonneg K O a hpos _ _) (tz_nonneg K O a hpos _ _)
  | succ x =>
    obtain ⟨p, hp⟩ := exists_add (Nat.succ_le_of_lt hj)
    rw [tz_eval K a (x + 1) 0 (x + 1) (by lib_nat), tz_eval K a j' 1 (x + p + 1) (by rw [hp]; lib_nat),
      tz_eval K a (x + 1) 1 x (by lib_nat), tz_eval K a j' 0 (x + p + 2) (by rw [hp]; lib_nat)]
    have h2 := lc_inner K O a hpos hlc x 1 p
    rw [show x + 1 + 1 + p = x + p + 2 by lib_nat, show x + 1 + p = x + p + 1 by lib_nat] at h2
    exact h2

section Main
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **The convolution of positive log-concave sequences is log-concave.** -/
theorem conv_logconcave (a b : Nat → R)
    (ha : ∀ n, Pos K O (a n)) (hla : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))
    (hb : ∀ n, Pos K O (b n)) (hlb : ∀ n, O.le (K.mul (b n) (b (n + 2))) (K.mul (b (n + 1)) (b (n + 1)))) (k : Nat) :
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
    exact O.mul_nonneg _ _ (minor_rows K O a ha hla k j j' h) (minor_cols K O b hb hlb j j' h)
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_ge h)]
    show O.le K.zero (K.mul K.zero _)
    rw [show ∀ z : R, K.mul K.zero z = K.zero from fun z => by lib_ring]
    exact O.le_refl _

end Main

end LibLCConv

#print axioms LibLCConv.minor_rows
#print axioms LibLCConv.minor_cols
#print axioms LibLCConv.conv_logconcave

#print axioms LibLCConv.le_of_sub_nonneg
#print axioms LibLCConv.sub_nonneg_of_le
#print axioms LibLCConv.sum_nonneg
#print axioms LibLCConv.tz_nonneg
#print axioms LibLCConv.tz_eval
#print axioms LibLCConv.tz_zero
