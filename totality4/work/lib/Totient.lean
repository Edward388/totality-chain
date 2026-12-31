/-
  lib/Totient.lean — T46 shared library, cycle 184: Euler φ (computable) and its value at primes.

    phi n             #{1 ≤ k ≤ n : gcd(k, n) = 1}   (LibFastGcd.fgcd)
    phi_prime         p prime (LibPrimePow.Prime) ⇒ phi p = p − 1   (form: phi (m+1) = m, m+1 prime)
    Test: phi 36 = 12, phi 97 = 96 (decide)
  Lean 4 core only, no axioms.
-/
import lib.FastGcd
import lib.PrimePow
import lib.BoolNat

namespace LibPhi
open LibFastGcd LibPrimePow

def cntUp (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cntUp n k + cond (Nat.beq (fgcd (k + 1) n) 1) 1 0

def phi (n : Nat) : Nat := cntUp n n

/-- For a prime p, 1 ≤ k < p is coprime to p. -/
theorem gcd_one {p k : Nat} (hp : Prime p) (hk1 : 1 ≤ k) (hk : k < p) : fgcd k p = 1 := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.lt_succ_self 0) hp.1
  cases hp.2 _ (fgcd_dvd_right k p) with
  | inl h => exact h
  | inr h =>
    exfalso
    have := fgcd_dvd_left k p
    rw [h] at this
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (LibOrd.le_of_dvd' hk1 this) hk)

theorem cnt_below {p : Nat} (hp : Prime p) : ∀ k, k < p → cntUp p k = k
  | 0, _ => rfl
  | k + 1, hk => by
    show cntUp p k + cond (Nat.beq (fgcd (k + 1) p) 1) 1 0 = k + 1
    rw [cnt_below hp k (Nat.lt_trans (Nat.lt_succ_self k) hk), gcd_one hp (Nat.succ_le_succ (Nat.zero_le k)) hk]
    rfl

/-- **φ(p) = p − 1.** -/
theorem phi_prime {m : Nat} (hp : Prime (m + 1)) : phi (m + 1) = m := by
  show cntUp (m + 1) m + cond (Nat.beq (fgcd (m + 1) (m + 1)) 1) 1 0 = m
  rw [cnt_below hp m (Nat.lt_succ_self m)]
  have hg : fgcd (m + 1) (m + 1) = m + 1 := by
    have hp0 : 0 < m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    apply Nat.le_antisymm (LibOrd.le_of_dvd' hp0 (fgcd_dvd_left _ _))
    exact LibOrd.le_of_dvd' (fgcd_pos hp0) (dvd_fgcd (LibGcd.dvd_refl' _) (LibGcd.dvd_refl' _))
  rw [hg]
  have : Nat.beq (m + 1) 1 = false := LibBoolNat.ne_beq (fun e => Nat.lt_irrefl _ (e ▸ hp.1))
  rw [this]; rfl

example : phi 36 = 12 := by decide
example : phi 97 = 96 := by decide

end LibPhi

#print axioms LibPhi.gcd_one
#print axioms LibPhi.phi_prime

#print axioms LibPhi.cnt_below
