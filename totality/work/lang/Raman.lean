/-
  lang/Raman — T47, cycle 585: **the Ramanujan bound at every good prime** for the CM forms 32a and 36a:
    |[q^p]η(4z)²η(8z)²|² ≤ 4p (p odd),   |[q^p]η(6z)⁴|² ≤ 4p (p > 3),
  i.e. |a_p| ≤ 2√p (from a_p = 2a with a² + b² = p, resp. a² + 3b² = p; 0 at inert p). Stated in ℕ through natAbs.
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Rec32
import lang.Ap36i

namespace Raman

open FTAChain HeckeMult GaussUnique Hecke32

theorem natsq (a : Int) : Int.natAbs (2 * a) * Int.natAbs (2 * a) = 4 * (Int.natAbs a * Int.natAbs a) := by
  rw [natAbs_two]; lib_nat

theorem sq_le (a b : Int) (c P : Nat) (h : a * a + Int.ofNat c * (b * b) = Int.ofNat P) :
    Int.natAbs (2 * a) * Int.natAbs (2 * a) ≤ 4 * P := by
  have hN : Int.natAbs a * Int.natAbs a + c * (Int.natAbs b * Int.natAbs b) = P :=
    Int.ofNat.inj (show Int.ofNat (Int.natAbs a) * Int.ofNat (Int.natAbs a) + Int.ofNat c * (Int.ofNat (Int.natAbs b) * Int.ofNat (Int.natAbs b)) = Int.ofNat P by
      rw [← sq_natAbs, ← sq_natAbs]; exact h)
  rw [natsq, ← hN]
  exact Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)

/-- **32a, split p.** -/
theorem raman32_split (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    Int.natAbs (etaC (2 * (2 * k + 1) + 1 + 1 + 1)) * Int.natAbs (etaC (2 * (2 * k + 1) + 1 + 1 + 1)) ≤ 4 * (2 * (2 * k + 1) + 1 + 1 + 1) := by
  obtain ⟨a, b, hab, hP, _⟩ := SignCM3.ap_primary k hpr
  rw [etaC_c, HeckePrime.c_p (2 * (2 * k + 1) + 1) hpr a b hab hP]
  exact sq_le a b 1 _ ((show a * a + Int.ofNat 1 * (b * b) = a * a + b * b by show a * a + 1 * (b * b) = _; lib_int).trans hab)

/-- **32a, inert p.** -/
theorem raman32_inert (r : Nat) (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * r) + 1 + 1 + 1) :
    Int.natAbs (etaC (2 * (2 * r) + 1 + 1 + 1)) * Int.natAbs (etaC (2 * (2 * r) + 1 + 1 + 1)) ≤ 4 * (2 * (2 * r) + 1 + 1 + 1) := by
  rw [etaC_inert r hq]; exact Nat.zero_le _

/-- **36a, split p.** -/
theorem raman36_split (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat) (hN : 2 * m + 1 + 1 = 3 * N) :
    Int.natAbs (Hecke36.etaC36 (2 * m + 1 + 1 + 1)) * Int.natAbs (Hecke36.etaC36 (2 * m + 1 + 1 + 1)) ≤ 4 * (2 * m + 1 + 1 + 1) := by
  obtain ⟨a, b, hab, _, hS⟩ := CubicSign.cubic_exact m hpr N hN
  rw [Hecke36.ap36_split m hpr N hN, hS]
  exact sq_le a b 3 _ hab

/-- **36a, inert p.** -/
theorem raman36_inert (m c : Nat) (hc : 2 * m + 1 + 1 + 1 + 1 = 3 * (c + 1)) :
    Int.natAbs (Hecke36.etaC36 (2 * m + 1 + 1 + 1)) * Int.natAbs (Hecke36.etaC36 (2 * m + 1 + 1 + 1)) ≤ 4 * (2 * m + 1 + 1 + 1) := by
  rw [Hecke36.etaC36_inert m c hc]; exact Nat.zero_le _

end Raman

#print axioms Raman.natsq
#print axioms Raman.sq_le
#print axioms Raman.raman32_split
#print axioms Raman.raman32_inert
#print axioms Raman.raman36_split
#print axioms Raman.raman36_inert
