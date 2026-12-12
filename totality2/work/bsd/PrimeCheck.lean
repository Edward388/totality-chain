/-
  bsd/PrimeCheck.lean — T39 cycle 99: a sound primality check (trial division by rfl ⇒ Pr p).

  Lean 4 core plus FTAChain (Pr, Dv), QRChain (rem, rem_zero_of_dv). The Bool check
      noDiv p k  =  "no d with 2 ≤ d < k + 2 divides p"   (by rem)
  is sound: noDiv p (p − 2) = true and 2 ≤ p ⇒ Pr p. Instances: Pr 3, 7, 11, 19, 43, 67 (so the a_p = 0
  theorems nE_ss, nE_cm3 apply at concrete primes without hand proofs).
-/
import QRChain
import lib.Semi
import bsd.SupersingularCount
import bsd.CubeCount

namespace PrimeCheck
open FTAChain FrobChain QRChain

def noDiv (p : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => noDiv p k && !(Nat.beq (rem (k + 2) p) 0)

theorem noDiv_spec (p : Nat) : ∀ k, noDiv p k = true → ∀ d, 2 ≤ d → d < k + 2 → ¬ Dv d p
  | 0, _, d, h2, hk, _ => absurd (Nat.lt_of_lt_of_le hk h2) (Nat.lt_irrefl d)
  | k + 1, h, d, h2, hk, hd => by
    have h' : noDiv p k = true ∧ (!(Nat.beq (rem (k + 2) p) 0)) = true := by
      cases e1 : noDiv p k <;> cases e2 : (!(Nat.beq (rem (k + 2) p) 0)) <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; unfold noDiv at h; rw [e1, e2] at h; exact Bool.noConfusion h)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl e =>
      -- d = k + 2
      subst e
      have z : rem (k + 1 + 1) p = 0 := rem_zero_of_dv (k + 1) p hd
      have : Nat.beq (rem (k + 2) p) 0 = true := by rw [show k + 2 = k + 1 + 1 from rfl, z]; rfl
      rw [this] at h'; exact Bool.noConfusion h'.2
    | inr l => exact noDiv_spec p k h'.1 d h2 l hd

theorem pr_of_check (j : Nat) (h : noDiv (j + 2) j = true) : Pr (j + 2) := by
  refine ⟨⟨j, rfl⟩, ?_⟩
  intro d hd
  cases hd with
  | intro q hq =>
    match d, q, hq with
    | 0, q, hq => rw [Nat.mul_zero] at hq; exact Nat.noConfusion hq
    | 1, _, _ => exact Or.inl rfl
    | d + 2, 0, hq => rw [Nat.zero_mul] at hq; exact Nat.noConfusion hq
    | d + 2, q + 1, hq =>
      -- d + 2 ≤ j + 2
      have hle : d + 2 ≤ j + 2 := by
        rw [hq]; exact Nat.le_trans (Nat.le_refl _) (by
          have e : (q + 1) * (d + 2) = q * (d + 2) + (d + 2) := by lib_nat
          rw [e]; exact Nat.le_add_left _ _)
      cases Nat.eq_or_lt_of_le hle with
      | inl e => exact Or.inr e
      | inr l => exact absurd ⟨q + 1, hq⟩ (noDiv_spec (j + 2) j h (d + 2) (Nat.le_add_left 2 d) l)

set_option maxRecDepth 100000 in
theorem pr3 : Pr 3 := pr_of_check 1 rfl
set_option maxRecDepth 100000 in
theorem pr7 : Pr 7 := pr_of_check 5 rfl
set_option maxRecDepth 100000 in
theorem pr11 : Pr 11 := pr_of_check 9 rfl
set_option maxRecDepth 100000 in
theorem pr19 : Pr 19 := pr_of_check 17 rfl
set_option maxRecDepth 100000 in
theorem pr43 : Pr 43 := pr_of_check 41 rfl
set_option maxRecDepth 100000 in
theorem pr67 : Pr 67 := pr_of_check 65 rfl

/-- Instances: a_p = 0 at concrete primes, every D. -/
theorem ss7 (D : Nat) : SupersingularCount.affSS 7 D + 1 = 8 := SupersingularCount.nE_ss 1 D pr7
theorem ss43 (D : Nat) : SupersingularCount.affSS 43 D + 1 = 44 := SupersingularCount.nE_ss 10 D pr43
theorem cm11 (D : Nat) : CubeCount.affC 11 D + 1 = 12 := CubeCount.nE_cm3 1 D pr11

end PrimeCheck

#print axioms PrimeCheck.noDiv_spec
#print axioms PrimeCheck.pr_of_check
#print axioms PrimeCheck.pr3
#print axioms PrimeCheck.pr7
#print axioms PrimeCheck.pr11
#print axioms PrimeCheck.pr19
#print axioms PrimeCheck.pr43
#print axioms PrimeCheck.pr67
#print axioms PrimeCheck.ss7
#print axioms PrimeCheck.ss43
#print axioms PrimeCheck.cm11
