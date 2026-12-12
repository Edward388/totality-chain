/-
  lib/PrimeTest.lean — T46 shared library, cycle 123: trial-division primality test (up to √p, with proof).

    noDivB p r            p mod d ≠ 0 for all d with 2 ≤ d ≤ r (verified fast remainder LibVal.qr)
    isPrimeB p            2 ≤ p and noDivB p (isqrt p)
    isPrimeB_sound        isPrimeB p = true ⇒ the divisors of p are 1 or p
    prime1_of             isPrimeB (k+1) = true ⇒ LibZp.Prime1 k
    Test: 1000003 is prime (decide), so LibLegC.qr_of_pm by computation alone
  (the primes of agent2 MonskyCheck, the last condition for computed Legendre symbols.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegCompute
import lib.ISqrt

namespace LibPrimeTest
open LibMod LibVal LibISqrt

def noDivB (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => cond (Nat.beq (qr (d + 2) p).2 0) false (noDivB p (d + 1))

theorem noDivB_spec (p : Nat) : ∀ r, noDivB p r = true → ∀ d, 2 ≤ d → d ≤ r → ¬ d ∣ p
  | 0, _, d, h2, hr, _ => absurd (Nat.le_trans h2 hr) (by decide)
  | 1, _, d, h2, hr, _ => absurd (Nat.le_trans h2 hr) (by decide)
  | r + 2, h, d, h2, hr, hd => by
    unfold noDivB at h
    cases hb : Nat.beq (qr (r + 2) p).2 0
    · rw [hb] at h
      cases Nat.lt_or_eq_of_le hr with
      | inl hl => exact noDivB_spec p (r + 1) h d h2 (Nat.le_of_lt_succ hl) hd
      | inr he =>
        rw [he] at hd
        have hpos : 0 < r + 2 := Nat.succ_le_succ (Nat.zero_le _)
        have := md_zero_of_dvd hpos hd
        rw [← (qr_spec hpos p).2] at this
        rw [this] at hb; exact Bool.noConfusion hb
    · rw [hb] at h; exact Bool.noConfusion h

def isPrimeB (p : Nat) : Bool := cond (Nat.ble 2 p) (noDivB p (isqrt p)) false

/-- **Soundness.** -/
theorem isPrimeB_sound {p : Nat} (h : isPrimeB p = true) : ∀ d, d ∣ p → d = 1 ∨ d = p := by
  unfold isPrimeB at h
  cases h2 : Nat.ble 2 p
  · rw [h2] at h; exact Bool.noConfusion h
  · rw [h2] at h
    have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true h2
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp2
    have nd := noDivB_spec p _ h
    have ⟨s1, s2⟩ := isqrt_spec p
    intro d ⟨e, he⟩
    -- d·e = p
    cases d with
    | zero => rw [he, show 0 * e = 0 by lib_nat] at hp0; exact absurd hp0 (Nat.lt_irrefl 0)
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        right
        cases e with
        | zero => rw [he, show (d + 2) * 0 = 0 by lib_nat] at hp0; exact absurd hp0 (Nat.lt_irrefl 0)
        | succ e =>
          cases e with
          | zero => rw [he]; lib_nat
          | succ e =>
            exfalso
            -- d+2 ≤ √p or e+2 ≤ √p
            cases Nat.lt_or_ge (isqrt p) (d + 2) with
            | inr hle => exact nd (d + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))) hle ⟨e + 2, he⟩
            | inl hgt =>
              cases Nat.lt_or_ge (isqrt p) (e + 2) with
              | inr hle =>
                exact nd (e + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le e))) hle ⟨d + 2, by rw [he]; lib_nat⟩
              | inl hgt2 =>
                have := Nat.mul_le_mul hgt hgt2
                rw [← he] at this
                exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le s2 this)

theorem prime1_of {k : Nat} (h : isPrimeB (k + 1) = true) : LibZp.Prime1 k := isPrimeB_sound h

set_option maxRecDepth 20000 in
example : isPrimeB 1000003 = true := by decide
set_option maxRecDepth 20000 in
example : isPrimeB 1000001 = false := by decide
example : isPrimeB 10007 = true := by decide

end LibPrimeTest

#print axioms LibPrimeTest.noDivB_spec
#print axioms LibPrimeTest.isPrimeB_sound
#print axioms LibPrimeTest.prime1_of
