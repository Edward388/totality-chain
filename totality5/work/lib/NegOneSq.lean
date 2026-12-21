/-
  lib/NegOneSq.lean — T46 shared library: the first supplementary law inside a ring R of characteristic
  p = 2m + 1 without zero divisors (1 ≠ 0):  −1 is a square of some 1 ≤ i ≤ m  iff  m is even.
    parity             m = t + t  or  m = t + t + 1
    pw_neg_one_even    (−1)^(t+t) = 1
    pw_neg_one_odd     (−1)^(t+t+1) = −1
    neg_one_sq_of_even m even ⇒ −1 = i²
    even_of_neg_one_sq −1 = i² (1 ≤ i ≤ m) ⇒ m even
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerCritRing

namespace LibNegOneSq
open DetChain LibRing

theorem parity : ∀ m : Nat, (∃ t, m = t + t) ∨ (∃ t, m = t + t + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 => match parity m with
    | Or.inl ⟨t, h⟩ => Or.inr ⟨t, by rw [h]⟩
    | Or.inr ⟨t, h⟩ => Or.inl ⟨t + 1, by rw [h]; lib_nat⟩

variable {R : Type} (K : CRing R)

theorem pw_one_n : ∀ n : Nat, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one_n n]; lib_ring

theorem pw_neg_one_even (t : Nat) : pw K (K.neg K.one) (t + t) = K.one := by
  rw [LibEuler.pw_add_r, ← LibEuler.mul_pw_r, show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, pw_one_n]

theorem pw_neg_one_odd (t : Nat) : pw K (K.neg K.one) (t + t + 1) = K.neg K.one := by
  show K.mul (pw K (K.neg K.one) (t + t)) (K.neg K.one) = K.neg K.one
  rw [pw_neg_one_even]; lib_ring

variable [DecidableEq R] (m : Nat) (hp : LibZp.Prime1 (m + m)) (hc : castN K (m + m + 1) = K.zero)

include hp hc in
/-- **m even ⇒ −1 is a square** (of some 1 ≤ i ≤ m). -/
theorem neg_one_sq_of_even (hK : NoZD K) (h10 : K.one ≠ K.zero) (t : Nat) (ht : m = t + t) :
    ∃ i, 0 < i ∧ i ≤ m ∧ K.neg K.one = K.mul (castN K i) (castN K i) :=
  LibEulerCritRing.euler_sq K m hp hc hK h10 _ (by rw [ht]; exact pw_neg_one_even K t)

omit [DecidableEq R] in
include hp hc in
/-- **−1 a square ⇒ m even.** -/
theorem even_of_neg_one_sq (hK : NoZD K) (h10 : K.one ≠ K.zero) (i : Nat) (h0 : 0 < i) (hi : i ≤ m)
    (h : K.neg K.one = K.mul (castN K i) (castN K i)) : ∃ t, m = t + t := by
  have h1 : pw K (K.neg K.one) m = K.one := by
    rw [h]; exact LibPtSqSplit.root_sq K m hp hc hK h10 i h0
      (Nat.lt_succ_of_le (Nat.le_trans hi (Nat.le_add_left m m)))
  cases parity m with
  | inl he => exact he
  | inr ho =>
    obtain ⟨t, ht⟩ := ho
    rw [ht, pw_neg_one_odd] at h1
    exact absurd h1.symm (LibEulerCritRing.one_ne_neg_one K m hp hc h10)

end LibNegOneSq

#print axioms LibNegOneSq.parity
#print axioms LibNegOneSq.pw_one_n
#print axioms LibNegOneSq.pw_neg_one_even
#print axioms LibNegOneSq.pw_neg_one_odd
#print axioms LibNegOneSq.neg_one_sq_of_even
#print axioms LibNegOneSq.even_of_neg_one_sq
