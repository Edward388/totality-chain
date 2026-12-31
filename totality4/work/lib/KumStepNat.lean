/-
  lib/KumStepNat.lean — T46 shared library (G1572): when a Kummer step of prime degree r is available in a tower over 𝔽_q
  (it needs r ∣ |F| − 1): r prime, r ∤ q, (r − 1) ∣ D ⇒ q^D = r·M + 1 (Fermat, via LibEulerCor.md_pow_reduce).
  Repeating: q^D = rM + 1 ⇒ q^(D·s) = rM' + 1 for every s.

    step_nat     r = r1 + 1 prime, r ∤ q, D = r1·t ⇒ ∃ M, q^D = r·M + 1
    step_mul     q^D = r·M + 1 ⇒ ∃ M', q^(D·s) = r·M' + 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerCor
import lib.Totient
import lib.HeckeVd

namespace LibKumStepNat
open LibMod LibFastGcd LibPhi LibEulerPhi LibEulerCor

/-- **Fermat in a tower.** -/
theorem step_nat (r1 : Nat) (hr : LibPrimePow.Prime (r1 + 1)) (q : Nat) (hq : ¬ (r1 + 1) ∣ q) (D t : Nat) (hD : D = r1 * t) :
    ∃ M, q ^ D = (r1 + 1) * M + 1 := by
  have hg : fgcd q (r1 + 1) = 1 := LibHeckeVd.cop_of_prime hr.2 hq _ (fgcd_dvd_left q (r1 + 1)) (fgcd_dvd_right q (r1 + 1))
  have e := md_pow_reduce hr.1 hg D
  rw [phi_prime hr, hD] at e
  have hr1 : 0 < r1 := by
    cases r1 with
    | zero => exact absurd hr.1 (Nat.lt_irrefl 1)
    | succ r => exact Nat.zero_lt_succ r
  rw [md_zero_of_dvd hr1 ⟨t, rfl⟩, show q ^ 0 = 1 from rfl, md_of_lt (Nat.zero_lt_succ r1) hr.1] at e
  refine ⟨dv (r1 + 1) (q ^ (r1 * t)), ?_⟩
  have s := spec (r1 + 1) (q ^ (r1 * t))
  rw [e] at s
  rw [hD]; exact s

theorem pow_add (q a : Nat) : ∀ b, q ^ (a + b) = q ^ a * q ^ b
  | 0 => by show q ^ a = q ^ a * 1; rw [Nat.mul_one]
  | b + 1 => by
    show q ^ (a + b) * q = q ^ a * (q ^ b * q)
    rw [pow_add q a b]; generalize q ^ a = x; generalize q ^ b = y; lib_nat

theorem step_mul (q r D M : Nat) (h : q ^ D = r * M + 1) : ∀ s, ∃ M', q ^ (D * s) = r * M' + 1
  | 0 => ⟨0, by show 1 = r * 0 + 1; rw [Nat.mul_zero]⟩
  | s + 1 => match step_mul q r D M h s with
    | ⟨M', hM'⟩ => ⟨M' * r * M + M' + M, by
        show q ^ (D * s + D) = _
        rw [pow_add q (D * s) D, hM', h]; lib_nat⟩

end LibKumStepNat

#print axioms LibKumStepNat.step_nat
#print axioms LibKumStepNat.step_mul

#print axioms LibKumStepNat.pow_add
