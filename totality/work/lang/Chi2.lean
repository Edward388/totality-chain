/-
  lang/Chi2 — T48, cycle 601: **χ(−2) = −1 at the primes p ≡ 5, 7 (mod 8)** in the QChar setting (p = 2m + 3):
  p = 8k + 5: χ(−1) = 1, χ(2) = −1 (TwoSupp.two_8m5); p = 8k + 7: χ(−1) = −1, χ(2) = 1 (TwoSupp.two_8m7), bridged through
  Inf3mod8.sq_rem/md_rem as in Inf7m8. With CM2: a_p(y² = x³ + 4x² + 2x) = 0 at every p ≡ 5, 7 (mod 8).
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.CM2
import lang.Inf3mod8
import lang.TwoSupp

namespace SqCount

open FTAChain ZMod YMChain FiniteRecChain QChar

variable (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)

theorem neg_one_ne : (K m).neg (K m).one ≠ (K m).one := QChar.ne_pm m

theorem m1_even : ∀ N, Frobenius.pw (K m) ((K m).neg (K m).one) (2 * N) = (K m).one
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat]
    show (K m).mul ((K m).mul (Frobenius.pw (K m) ((K m).neg (K m).one) (2 * N)) ((K m).neg (K m).one)) ((K m).neg (K m).one) = _
    rw [m1_even N]; lib_ring

theorem chi_m1_even (N : Nat) (h : m + 1 = 2 * N) : chi m ((K m).neg (K m).one) = 1 := by
  apply chi_one_of
  · exact fun e => PowerSum.one_ne_zero' (2 * m + 1) (by
      calc (K m).one = (K m).neg ((K m).neg (K m).one) := by lib_ring
        _ = _ := by rw [e]; lib_ring)
  · rw [h]; exact m1_even m N

theorem chi_m1_odd (N : Nat) (h : m + 1 = 2 * N + 1) : chi m ((K m).neg (K m).one) = -1 := by
  apply chi_neg_of
  · exact fun e => PowerSum.one_ne_zero' (2 * m + 1) (by
      calc (K m).one = (K m).neg ((K m).neg (K m).one) := by lib_ring
        _ = _ := by rw [e]; lib_ring)
  · rw [h]
    show (K m).mul (Frobenius.pw (K m) ((K m).neg (K m).one) (2 * N)) ((K m).neg (K m).one) ≠ _
    rw [m1_even m N, (K m).one_mul]; exact neg_one_ne m

include hpr in
/-- p = 8k + 5: χ(2) = −1. -/
theorem chi_two_5 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 5) : chi m ((K m).add (K m).one (K m).one) = -1 := by
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := GaussSplit.two_ne_zero (2 * m)
  apply chi_neg_of m _ h2
  intro hq
  obtain ⟨z, hz⟩ := (NthPow.nth_crit (2 * m + 1) hpr 2 (m + 1) (by lib_nat) _ h2).mpr hq
  have hz' : (ring (2 * m + 1 + 1)).mul (mk (2 * m + 1 + 1) z.val) (mk (2 * m + 1 + 1) z.val) = mk (2 * m + 1 + 1) 2 := by
    rw [mk_val, Inf3mod8.two_eq, ← hz]; show _ = (K m).mul ((K m).mul (K m).one z) z; lib_ring
  have hsq := Inf3mod8.sq_rem (2 * m + 1) z.val hz'
  exact absurd hsq (fun hh => TwoSupp.two_8m5 k (by
      have e : (k + k + 1) + ((k + k + 1) + 0) + ((k + k + 1) + ((k + k + 1) + 0)) + 1 = 2 * m + 1 + 1 + 1 := by rw [hp]; lib_nat
      rw [e]; exact ⟨⟨2 * m + 1, rfl⟩, hpr⟩)
    ⟨z.val, by
      have e : (k + k + 1) + ((k + k + 1) + 0) + ((k + k + 1) + ((k + k + 1) + 0)) + 1 = 2 * m + 1 + 1 + 1 := by rw [hp]; lib_nat
      rw [e]; exact hh⟩)

include hpr in
/-- p = 8k + 7: χ(2) = 1. -/
theorem chi_two_7 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 7) : chi m ((K m).add (K m).one (K m).one) = 1 := by
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := GaussSplit.two_ne_zero (2 * m)
  have e : (k + k + 1) + ((k + k + 1) + 1) + ((k + k + 1) + ((k + k + 1) + 1)) + 1 = 2 * m + 1 + 1 + 1 := by rw [hp]; lib_nat
  obtain ⟨x, hx⟩ := TwoSupp.two_8m7 k (by rw [e]; exact ⟨⟨2 * m + 1, rfl⟩, hpr⟩)
  rw [e] at hx
  have hmk : mk (2 * m + 1 + 1) (x * x) = mk (2 * m + 1 + 1) 2 :=
    Subtype.ext (by show md (2 * m + 1 + 1) (x * x) = md (2 * m + 1 + 1) 2; rw [Inf3mod8.md_rem, Inf3mod8.md_rem]; exact hx)
  have hsq : (K m).mul (mk (2 * m + 1 + 1) x) (mk (2 * m + 1 + 1) x) = (K m).add (K m).one (K m).one := by
    rw [TwoPower.mk_mul, hmk, Inf3mod8.two_eq]
  have hx0 : mk (2 * m + 1 + 1) x ≠ (K m).zero := fun e0 => h2 (by rw [← hsq, e0]; lib_ring)
  rw [← hsq]; exact chi_sq m hpr _ hx0

include hpr in
/-- **χ(−2) = −1 for p ≡ 5, 7 (mod 8).** -/
theorem chi_m2 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 5 ∨ 2 * m + 1 + 1 + 1 = 8 * k + 7) : chi m ((K m).neg ((K m).add (K m).one (K m).one)) = -1 := by
  rw [show (K m).neg ((K m).add (K m).one (K m).one) = (K m).mul ((K m).neg (K m).one) ((K m).add (K m).one (K m).one) by lib_ring, chi_mul m hpr]
  rcases hp with h | h
  · have hm : m + 1 = 2 * (2 * k + 1) := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1)
      (Nat.succ.inj ((show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat).trans (h.trans (by lib_nat))))
    rw [chi_m1_even m _ hm, chi_two_5 m hpr k h]; rfl
  · have hm : m + 1 = 2 * (2 * k + 1) + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1)
      (Nat.succ.inj ((show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat).trans (h.trans (by lib_nat))))
    rw [chi_m1_odd m _ hm, chi_two_7 m hpr k h]; rfl

include hpr in
/-- **CM by ℤ[√−2] at the inert primes**: Σ_x χ(x³ + 4x² + 2x) = 0 for p ≡ 5, 7 (mod 8). -/
theorem cm2_mod8 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 5 ∨ 2 * m + 1 + 1 + 1 = 8 * k + 7) :
    sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) x)) ((K m).add (K m).one (K m).one)))) (ConicSum.L m) = 0 :=
  cm2_inert m hpr (chi_m2 m hpr k hp)

end SqCount

#print axioms SqCount.neg_one_ne
#print axioms SqCount.m1_even
#print axioms SqCount.chi_m1_even
#print axioms SqCount.chi_m1_odd
#print axioms SqCount.chi_two_5
#print axioms SqCount.chi_two_7
#print axioms SqCount.chi_m2
#print axioms SqCount.cm2_mod8
