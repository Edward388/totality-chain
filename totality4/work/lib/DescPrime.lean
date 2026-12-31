/-
  lib/DescPrime.lean — T46 shared library (G2322, for agent1 T51/G4 (sw2c, lang/Desc11 for any prime) and agent2):
  a prime is not a square ratio.  For a prime q (only divisors 1 and q, q ≥ 2) and integers r, s:
      q·s² = r²  ⇒  s = 0 ∧ r = 0
  by descent: q ∣ r² ⇒ q ∣ r (Euclid, lib/NormPiA.euclid_int), r = q r′ ⇒ s² = q r′² ⇒ s = q s′ ⇒ q s′² = r′²,
  |s′| < |s| (fuel n ≥ |s|, no well-founded recursion).
    desc_fuel     the statement for |s| ≤ n
    desc_prime    q s s = r r ⇒ s = 0 ∧ r = 0
    sq_zero       r r = 0 ⇒ r = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiA
import lib.NatLe

namespace LibDescPrime
open LibInt LibGcd LibNormPiA

theorem sq_zero {r : Int} (h : r * r = 0) : r = 0 := (int_noZD r r h).elim id id

theorem step_le {q m n : Nat} (hq : 2 ≤ q) (h : q * (m + 1) ≤ n + 1) : m + 1 ≤ n := by
  have h2 : m + 1 + 1 ≤ q * (m + 1) := by
    cases q with
    | zero => exact absurd hq (by decide)
    | succ q => cases q with
      | zero => exact absurd hq (by decide)
      | succ q => lib_nat_le
  exact Nat.le_of_succ_le_succ (Nat.le_trans h2 h)

theorem dvd_of_sq {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) {z : Int} (h : IDv (p : Int) (z * z)) : IDv (p : Int) z :=
  (euclid_int hP h).elim id id

theorem desc_fuel {q : Nat} (hP : ∀ d, d ∣ q → d = 1 ∨ d = q) (hq : 2 ≤ q) :
    ∀ n : Nat, ∀ r s : Int, s.natAbs ≤ n → (q : Int) * (s * s) = r * r → s = 0
  | 0, r, s, hs, _ => by
    cases s with
    | ofNat k => cases k with
      | zero => rfl
      | succ k => exact absurd hs (by intro h; exact Nat.noConfusion (Nat.le_zero.mp h))
    | negSucc k => exact absurd hs (by intro h; exact Nat.noConfusion (Nat.le_zero.mp h))
  | n + 1, r, s, hs, h => by
    have hq0 : (q : Int) ≠ 0 := natCast_ne (Nat.lt_of_lt_of_le (by decide) hq)
    -- q ∣ r
    have hr : IDv (q : Int) r := dvd_of_sq hP ⟨s * s, h.symm⟩
    obtain ⟨r', hr'⟩ := hr
    -- s² = q r'²
    have e1 : (q : Int) * (s * s) = (q : Int) * ((q : Int) * (r' * r')) := by rw [h, hr']; lib_int
    have e2 : s * s = (q : Int) * (r' * r') := cancel_int hq0 e1
    have hs' : IDv (q : Int) s := dvd_of_sq hP ⟨r' * r', e2⟩
    obtain ⟨s', hs''⟩ := hs'
    have e3 : (q : Int) * ((q : Int) * (s' * s')) = (q : Int) * (r' * r') := by rw [← e2, hs'']; lib_int
    have e4 : (q : Int) * (s' * s') = r' * r' := cancel_int hq0 e3
    -- |s'| < |s|
    have habs : s.natAbs = q * s'.natAbs := by rw [hs'', natAbs_mul]; rfl
    cases hk : s'.natAbs with
    | zero =>
      have : s' = 0 := by
        cases s' with
        | ofNat k => cases k with
          | zero => rfl
          | succ k => exact Nat.noConfusion hk
        | negSucc k => exact Nat.noConfusion hk
      rw [hs'', this]; rfl
    | succ m =>
      have hle : m + 1 ≤ n := step_le hq (by rw [← hk, ← habs]; exact hs)
      have z := desc_fuel hP hq n r' s' (by rw [hk]; exact hle) e4
      rw [hs'', z]; rfl

/-- **q·s² = r² ⇒ s = r = 0** for a prime q. -/
theorem desc_prime {q : Nat} (hP : ∀ d, d ∣ q → d = 1 ∨ d = q) (hq : 2 ≤ q) {r s : Int}
    (h : (q : Int) * (s * s) = r * r) : s = 0 ∧ r = 0 := by
  have hs := desc_fuel hP hq s.natAbs r s (Nat.le_refl _) h
  refine ⟨hs, sq_zero ?_⟩
  rw [← h, hs]; rfl

end LibDescPrime

#print axioms LibDescPrime.desc_fuel
#print axioms LibDescPrime.desc_prime

#print axioms LibDescPrime.sq_zero
#print axioms LibDescPrime.step_le
#print axioms LibDescPrime.dvd_of_sq
