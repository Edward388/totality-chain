/-
  lib/MobiusPow.lean — T46 shared library, cycle 298: divisors of prime powers.

    dvd_prime_pow    p prime, d ∣ p^k ⇒ ∃ j ≤ k, d = p^j
    mu_pow           p prime, k ≥ 2 ⇒ μ(p^k) = 0                               (cycle 299)
  Lean 4 core only, no axioms.
-/
import lib.MobiusPrime
import lib.ValMul

namespace LibMobiusPow
open DetChain LibRing LibSum LibSemi LibDivs LibMobius LibPrimePow LibMod

theorem dvd_prime_pow {p : Nat} (hp : Prime p) : ∀ (k d : Nat), d ∣ p ^ k → ∃ j, j ≤ k ∧ d = p ^ j
  | 0, d, h => ⟨0, Nat.le_refl 0, LibGcd.dvd_one' h⟩
  | k + 1, d, h => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    cases dvd_dec p d hp0 with
    | inl hpd =>
      obtain ⟨d', hd'⟩ := hpd
      have h2 : d' ∣ p ^ k := by
        obtain ⟨c, hc⟩ := h
        exact ⟨c, Nat.eq_of_mul_eq_mul_left hp0 (by rw [show p * (d' * c) = p * d' * c by lib_nat, ← hd', ← hc]; show p * p ^ k = p ^ k * p; lib_nat)⟩
      obtain ⟨j, hj, e⟩ := dvd_prime_pow hp k d' h2
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [hd', e]; show p * p ^ j = p ^ j * p; lib_nat⟩
    | inr hnd =>
      have hc : ∀ x, x ∣ d → x ∣ p → x = 1 := fun x hx1 hx2 => by
        cases hp.2 x hx2 with
        | inl e => exact e
        | inr e => rw [e] at hx1; exact absurd hx1 hnd
      have h2 : d ∣ p ^ k := LibGcd.gauss (n := p) hc (by show d ∣ p ^ k * p; exact h)
      obtain ⟨j, hj, e⟩ := dvd_prime_pow hp k d h2
      exact ⟨j, Nat.le_succ_of_le hj, e⟩

theorem pw_pos {p : Nat} (hp : 0 < p) : ∀ j, 0 < p ^ j
  | 0 => Nat.zero_lt_one
  | j + 1 => Nat.mul_pos (pw_pos hp j) hp

theorem pw_dvd_succ (p k : Nat) : p ^ k ∣ p ^ (k + 1) := ⟨p, rfl⟩

theorem pw_lt_succ {p : Nat} (hp : 1 < p) (k : Nat) : p ^ k < p ^ (k + 1) := by
  have h0 := pw_pos (Nat.lt_trans Nat.zero_lt_one hp) k
  obtain ⟨a, ha⟩ := LibNatSub.le_ex hp
  show p ^ k < p ^ k * p
  generalize p ^ k = X at h0
  rw [ha]
  obtain ⟨b, hb⟩ := LibNatSub.le_ex (show 1 ≤ X from h0)
  rw [hb]
  show (1 + b) + 1 ≤ (1 + b) * (1 + 1 + a)
  rw [show (1 + b) * (1 + 1 + a) = ((1 + b) + 1) + (b + (1 + b) * a) by lib_nat]
  exact Nat.le_add_right _ _

variable {R : Type} (K : CRing R)

/-- Σ_{d ∣ p^(k+1)} = μ-sum over p^(k+1) :: divs (p^k). -/
theorem sum_divs_pow {p : Nat} (hp : Prime p) (k : Nat) (f : Nat → R) :
    sum (toSemi K) f (divs (p ^ (k + 1))) = K.add (f (p ^ (k + 1))) (sum (toSemi K) f (divs (p ^ k))) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hpk := pw_pos hp0 k
  have hpk1 := pw_pos hp0 (k + 1)
  have hlt := pw_lt_succ hp.1 k
  have hdist : LibPoly.Dist (p ^ (k + 1) :: divs (p ^ k)) := by
    refine ⟨fun b hb e => ?_, LibDivsDist.divs_dist _⟩
    have hb1 := (mem_divsUpTo hb).2.1
    rw [e] at hb1; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hb1 hlt)
  show _ = sum (toSemi K) f (p ^ (k + 1) :: divs (p ^ k))
  apply LibCharOrth.sum_dist_eq K f _ _ (LibDivsDist.divs_dist _) hdist
  · intro d hd
    obtain ⟨j, hj, e⟩ := dvd_prime_pow hp (k + 1) d (mem_divs hd).2
    cases Nat.eq_or_lt_of_le hj with
    | inl ej => rw [e, ej]; exact .head _
    | inr lj =>
      apply List.Mem.tail
      obtain ⟨t, ht⟩ := LibNatSub.le_ex (Nat.le_of_lt_succ lj)
      exact divs_of hpk (mem_divs hd).1 ⟨p ^ t, by rw [e, ht]; exact LibValMul.pow_add' p j t⟩
  · intro d hd
    cases hd with
    | head => exact divs_of hpk1 hpk1 ⟨1, by lib_nat⟩
    | tail _ h' =>
      exact divs_of hpk1 (mem_divs h').1 (LibMobiusInv.dvd_trans' (mem_divs h').2 (pw_dvd_succ p k))

theorem le_pw {p : Nat} (hp : 0 < p) (j : Nat) : p ≤ p ^ (j + 1) := by
  obtain ⟨b, hb⟩ := LibNatSub.le_ex (pw_pos hp j)
  show p ≤ p ^ j * p
  rw [hb, show (1 + b) * p = p + b * p by lib_nat]; exact Nat.le_add_right _ _

/-- **μ(p^k) = 0 (k ≥ 2).** -/
theorem mu_pow {p : Nat} (hp : Prime p) (k : Nat) : mu K (p ^ (k + 1 + 1)) = K.zero := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hs := mu_sum K (p ^ (k + 1 + 1)) (Nat.le_trans hp.1 (le_pw hp0 (k + 1)))
  have hs2 := mu_sum K (p ^ (k + 1)) (Nat.le_trans hp.1 (le_pw hp0 k))
  rw [sum_divs_pow K hp (k + 1), hs2] at hs
  have : mu K (p ^ (k + 1 + 1)) = K.add (mu K (p ^ (k + 1 + 1))) K.zero := by lib_ring
  rw [this, hs]

end LibMobiusPow

#print axioms LibMobiusPow.dvd_prime_pow
#print axioms LibMobiusPow.sum_divs_pow
#print axioms LibMobiusPow.mu_pow

#print axioms LibMobiusPow.pw_pos
#print axioms LibMobiusPow.pw_dvd_succ
#print axioms LibMobiusPow.pw_lt_succ
#print axioms LibMobiusPow.le_pw
