/-
  lib/TwoRoots.lean — T46 shared library (G1672): for an odd prime p′ and two primes ℓ, r different from p′ there is a
  finite field of characteristic p′ containing an element of exact order ℓ and an element of exact order r.

    not_dvd_prime  q prime, q ≠ p′ ⇒ q ∤ p′
    two_roots      ∃ field of characteristic p′, w of order ℓ, v of order r
  Built on LibMixTower.deg_mult, LibKumStepNat.step_nat, LibMuEll.mu_ell.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MixTower
import lib.MuEll

namespace LibTwoRoots
open DetChain LibRing LibKumUnits LibKumTower LibKumTowerList

theorem not_dvd_prime (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (l1 : Nat) (hl : LibPrimePow.Prime (l1 + 1))
    (hne : l1 + 1 ≠ LibEulerCrit.k m + 1) : ¬ (l1 + 1) ∣ (LibEulerCrit.k m + 1) := fun hd =>
  match hp (l1 + 1) hd with
  | Or.inl h1 => by rw [h1] at hl; exact Nat.lt_irrefl 1 hl.1
  | Or.inr h2 => hne h2

/-- **A field of characteristic p′ with roots of unity of orders ℓ and r.** -/
theorem two_roots (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (l1 : Nat) (hl : LibPrimePow.Prime (l1 + 1))
    (hne : l1 + 1 ≠ LibEulerCrit.k m + 1) (r1 : Nat) (hr : LibPrimePow.Prime (r1 + 1)) (hner : r1 + 1 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = LibEulerCrit.k m ∧
      (∃ w : T, pw G.K w (l1 + 1) = G.K.one ∧ ∀ i, 0 < i → i < l1 + 1 → pw G.K w i ≠ G.K.one) ∧
      (∃ v : T, pw G.K v (r1 + 1) = G.K.one ∧ ∀ i, 0 < i → i < r1 + 1 → pw G.K v i ≠ G.K.one) := by
  have hl1 : 1 ≤ l1 := Nat.le_of_succ_le_succ hl.1
  have hr1 : 1 ≤ r1 := Nat.le_of_succ_le_succ hr.1
  have hU : usz (LibFpData.fpData m hp) + 1 = (LibFpData.fpData m hp).p1 + 1 := by
    show (erase _ _ _).length + 1 = _; rw [LibFpData.fpData_U]; rfl
  have h1n : 1 ≤ l1 * r1 := Nat.mul_le_mul hl1 hr1
  obtain ⟨T, G, hpG, D, k1, hD, hG⟩ := LibMixTower.deg_mult (LibFpData.fpData m hp) hU (l1 * r1) (l1 * r1) (Nat.le_refl _) h1n
  obtain ⟨M1, hM1⟩ := LibKumStepNat.step_nat l1 hl (LibEulerCrit.k m + 1) (not_dvd_prime m hp l1 hl hne) D (r1 * k1)
    (by rw [hD]; lib_nat)
  obtain ⟨M2, hM2⟩ := LibKumStepNat.step_nat r1 hr (LibEulerCrit.k m + 1) (not_dvd_prime m hp r1 hr hner) D (l1 * k1)
    (by rw [hD]; lib_nat)
  have hG' : usz G + 1 = (LibEulerCrit.k m + 1) ^ D := hG
  have u1 : usz G = (l1 + 1) * M1 := Nat.succ.inj (hG'.trans hM1)
  have u2 : usz G = (r1 + 1) * M2 := Nat.succ.inj (hG'.trans hM2)
  exact ⟨T, G, hpG, LibMuEll.mu_ell G (l1 + 1) M1 u1, LibMuEll.mu_ell G (r1 + 1) M2 u2⟩

end LibTwoRoots

#print axioms LibTwoRoots.not_dvd_prime
#print axioms LibTwoRoots.two_roots
