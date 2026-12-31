/-
  lib/ConvOdd.lean — T46 shared library (G2016, for agent1 T51 weight 2): products of odd power series.
  If a and b have only odd exponents (a (2i) = 0, b (2i) = 0), then with a' i = a (2i+1), b' i = b (2i+1)
  (the even case needs only a (2i) = 0):

    conv_odd_odd   conv a b (2n+1) = 0
    conv_odd_even  conv a b (2n+2) = conv a' b' n        (q·A(q²) · q·B(q²) = q²·(A·B)(q²))
  Arithmetic helpers (axiom-free, no omega): two_sub, two_sub_succ.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAnti
import lib.PairPartial

namespace LibConvOdd
open DetChain LibRing YMChain LibA0Telescope LibAntiTri LibAntiSym LibAntiHalf LibConvAnti LibPairPartial

theorem two_sub : ∀ (t n : Nat), t ≤ n → 2 * n - 2 * t = 2 * (n - t)
  | 0, _, _ => rfl
  | t + 1, 0, h => absurd h (Nat.not_succ_le_zero t)
  | t + 1, n + 1, h => by
    show 2 * n + 2 - (2 * t + 2) = 2 * (n + 1 - (t + 1))
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact two_sub t n (Nat.le_of_succ_le_succ h)

theorem two_le (t n : Nat) (h : t ≤ n) : 2 * t ≤ 2 * n := Nat.mul_le_mul_left 2 h

theorem two_sub_succ (t n : Nat) (h : t ≤ n) : 2 * n + 1 - 2 * t = 2 * (n - t) + 1 := by
  rw [LibAntiHalf.succ_sub' (2 * t) (2 * n) (two_le t n h), two_sub t n h]

variable {R : Type} (K : CRing R)

theorem conv_odd_odd (a b : Nat → R) (ha : ∀ i, a (2 * i) = K.zero) (hb : ∀ i, b (2 * i) = K.zero) (n : Nat) :
    conv K a b (2 * n + 1) = K.zero := by
  rw [conv_anti K (2 * n + 1) a b, anti_eq_ssum K (2 * n + 1)]
  show ssum K (fun j => K.mul (a j) (b (2 * n + 1 - j))) (2 * (n + 1)) = K.zero
  rw [ssum_pair K _ (n + 1)]
  rw [ssum_ext_lt K _ (fun _ => K.zero) (n + 1) (fun t ht => by
    show K.add (K.mul (a (2 * t)) (b (2 * n + 1 - 2 * t))) (K.mul (a (2 * t + 1)) (b (2 * n + 1 - (2 * t + 1)))) = K.zero
    rw [ha t, Nat.succ_sub_succ, two_sub t n (Nat.le_of_lt_succ ht), hb (n - t)]
    generalize b (2 * n + 1 - 2 * t) = x; generalize a (2 * t + 1) = y; lib_ring)]
  exact ssum_zero K _ (fun _ => rfl) (n + 1)

theorem conv_odd_even (a b : Nat → R) (ha : ∀ i, a (2 * i) = K.zero) (n : Nat) :
    conv K a b (2 * n + 2) = conv K (fun i => a (2 * i + 1)) (fun i => b (2 * i + 1)) n := by
  rw [conv_anti K (2 * n + 2) a b, anti_eq_ssum K (2 * n + 2),
    conv_anti K n (fun i => a (2 * i + 1)) (fun i => b (2 * i + 1)), anti_eq_ssum K n]
  show K.add (ssum K (fun j => K.mul (a j) (b (2 * n + 2 - j))) (2 * (n + 1))) (K.mul (a (2 * (n + 1))) (b (2 * n + 2 - 2 * (n + 1))))
    = ssum K (fun j => K.mul (a (2 * j + 1)) (b (2 * (n - j) + 1))) (n + 1)
  rw [ha (n + 1), ssum_pair K _ (n + 1)]
  rw [ssum_ext_lt K _ (fun j => K.mul (a (2 * j + 1)) (b (2 * (n - j) + 1))) (n + 1) (fun t ht => by
    show K.add (K.mul (a (2 * t)) (b (2 * n + 2 - 2 * t))) (K.mul (a (2 * t + 1)) (b (2 * n + 2 - (2 * t + 1))))
      = K.mul (a (2 * t + 1)) (b (2 * (n - t) + 1))
    rw [ha t, Nat.succ_sub_succ, two_sub_succ t n (Nat.le_of_lt_succ ht)]
    generalize b (2 * n + 2 - 2 * t) = x; generalize K.mul (a (2 * t + 1)) (b (2 * (n - t) + 1)) = y; lib_ring)]
  generalize ssum K (fun j => K.mul (a (2 * j + 1)) (b (2 * (n - j) + 1))) (n + 1) = S
  generalize b (2 * n + 2 - 2 * (n + 1)) = x
  lib_ring

end LibConvOdd

#print axioms LibConvOdd.two_sub
#print axioms LibConvOdd.two_sub_succ
#print axioms LibConvOdd.conv_odd_odd
#print axioms LibConvOdd.conv_odd_even

#print axioms LibConvOdd.two_le
