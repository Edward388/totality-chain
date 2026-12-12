/-
  lib/HeckePrime.lean — T46 shared library: the Hecke representatives of lib/HeckeRep for a prime p are
  [[p, 0], [0, 1]] and [[1, B], [0, p]] with 0 ≤ B < p, so T_p has p + 1 terms.
    sq_ne_self      p ≥ 2 ⇒ p p ≠ p
    hecke_prime     p prime, A D = p, B < D ⇒ (A, B, D) = (p, 0, 1) or (A = 1, D = p, B < p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeUniq

namespace LibHeckePrime

theorem sq_ne_self (q : Nat) (h : (q + 2) * (q + 2) = q + 2) : False := by
  have e : (q + 2) * (q + 2) = (q + 2) + ((q * q + 3 * q + 1) + 1) := by lib_nat
  rw [e] at h
  exact Nat.lt_irrefl (q + 2)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) (Nat.le_of_eq h))

theorem mul_one_eq (A : Nat) : A * 1 = A := Nat.mul_one A

/-- **Hecke representatives at a prime.** -/
theorem hecke_prime (p : Nat) (hp : 2 ≤ p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (A B D : Nat)
    (hAD : A * D = p) (hB : B < D) : (A = p ∧ B = 0 ∧ D = 1) ∨ (A = 1 ∧ D = p ∧ B < p) := by
  cases hP D ⟨A, by rw [Nat.mul_comm]; exact hAD.symm⟩ with
  | inl hD =>
    subst hD
    have hA : A = p := (mul_one_eq A).symm.trans hAD
    have hB0 : B = 0 := by
      cases B with
      | zero => rfl
      | succ b => exact absurd hB (fun h => Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ h))
    exact Or.inl ⟨hA, hB0, rfl⟩
  | inr hD =>
    subst hD
    cases hP A ⟨D, hAD.symm⟩ with
    | inl hA => exact Or.inr ⟨hA, rfl, hB⟩
    | inr hA =>
      subst hA
      obtain ⟨q, hq⟩ := Nat.le.dest hp
      subst hq
      exact (sq_ne_self q (by rw [Nat.add_comm 2 q] at hAD; exact hAD)).elim

end LibHeckePrime

#print axioms LibHeckePrime.sq_ne_self
#print axioms LibHeckePrime.mul_one_eq
#print axioms LibHeckePrime.hecke_prime
