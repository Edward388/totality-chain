/-
  lib/PowerSumsNat.lean — T46 shared library, cycle 148: closed forms of power sums (division-free form).

    s1 n = Σ_{i<n} i,  s2 n = Σ_{i<n} i²,  s3 n = Σ_{i<n} i³
    two_s1     2 s1 n = n (n − 1)          (in the form n = m + 1: 2 s1 (m+1) = (m+1) m)
    six_s2     6 s2 (m+1) = m (m+1) (2m+1)
    four_s3    4 s3 (m+1) = (m (m+1))²
    nicomachus 4 s3 = (2 s1)²  (i.e. Σ i³ = (Σ i)²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibPSN

def s1 : Nat → Nat
  | 0 => 0
  | n + 1 => s1 n + n

def s2 : Nat → Nat
  | 0 => 0
  | n + 1 => s2 n + n * n

def s3 : Nat → Nat
  | 0 => 0
  | n + 1 => s3 n + n * n * n

theorem two_s1 : ∀ m, 2 * s1 (m + 1) = (m + 1) * m
  | 0 => rfl
  | m + 1 => by
    show 2 * (s1 (m + 1) + (m + 1)) = (m + 1 + 1) * (m + 1)
    rw [show 2 * (s1 (m + 1) + (m + 1)) = 2 * s1 (m + 1) + 2 * (m + 1) by lib_nat, two_s1 m]; lib_nat

theorem six_s2 : ∀ m, 6 * s2 (m + 1) = m * (m + 1) * (2 * m + 1)
  | 0 => rfl
  | m + 1 => by
    show 6 * (s2 (m + 1) + (m + 1) * (m + 1)) = (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1)
    rw [show 6 * (s2 (m + 1) + (m + 1) * (m + 1)) = 6 * s2 (m + 1) + 6 * ((m + 1) * (m + 1)) by lib_nat, six_s2 m]; lib_nat

theorem four_s3 : ∀ m, 4 * s3 (m + 1) = (m * (m + 1)) * (m * (m + 1))
  | 0 => rfl
  | m + 1 => by
    show 4 * (s3 (m + 1) + (m + 1) * (m + 1) * (m + 1)) = ((m + 1) * (m + 1 + 1)) * ((m + 1) * (m + 1 + 1))
    rw [show 4 * (s3 (m + 1) + (m + 1) * (m + 1) * (m + 1)) = 4 * s3 (m + 1) + 4 * ((m + 1) * (m + 1) * (m + 1)) by lib_nat,
      four_s3 m]; lib_nat

/-- **Nicomachus.** Σ i³ = (Σ i)². -/
theorem nicomachus (m : Nat) : 4 * s3 (m + 1) = (2 * s1 (m + 1)) * (2 * s1 (m + 1)) := by
  rw [four_s3, two_s1]; lib_nat

end LibPSN

#print axioms LibPSN.two_s1
#print axioms LibPSN.six_s2
#print axioms LibPSN.four_s3
#print axioms LibPSN.nicomachus
