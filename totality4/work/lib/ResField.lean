/-
  lib/ResField.lean — T46 shared library (G1618): residue fields of ℤ[ζ_ℓ] of the exact size p^f.
  For primes ℓ ≠ p and any f ≥ 1 with ℓ ∣ p^f − 1 (e.g. f = ord_ℓ(p)) there is finite-field data of size exactly p^f,
  an element ζ of order exactly ℓ, and the reduction maps ℤ[x]/(x^ℓ − 1) → F and ℤ[ζ_ℓ] → F with t ↦ ζ.

    res_field      p = 2m + 3
    res_field2     p = 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FixFD
import lib.PhiRed
import lib.MuEll

namespace LibResField
open DetChain LibRing LibKumTower LibKumTowerList LibCycloRed LibPhiRed LibHeckeHom

theorem ne_one_of_ord {T : Type} (G : FFData T) (n : Nat) (ζ : T) (h2 : ∀ i, 0 < i → i < n + 2 → pw G.K ζ i ≠ G.K.one) :
    ζ ≠ G.K.one := fun e =>
  h2 1 (Nat.zero_lt_succ 0) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (by rw [e]; exact LibFermat.pw_one G.K 1)

/-- **The residue field 𝔽_{p^f} of ℤ[ζ_ℓ]** (p odd). -/
theorem res_field (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n f : Nat) (hf : 1 ≤ f)
    (M : Nat) (hM : (LibEulerCrit.k m + 1) ^ f = (n + 2) * M + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = LibEulerCrit.k m ∧ usz G + 1 = (LibEulerCrit.k m + 1) ^ f ∧
      ∃ ζ : T, pw G.K ζ (n + 2) = G.K.one ∧ (∀ i, 0 < i → i < n + 2 → pw G.K ζ i ≠ G.K.one) ∧
      IsHom (cycR (n + 1)) G.K (red G.K (n + 1) ζ) ∧ IsHom (phiR n) G.K (redP G.K n ζ) := by
  obtain ⟨T, G, hpG, hG⟩ := LibFixFD.exact_ff m hp f hf
  have hU : usz G = (n + 2) * M := Nat.succ.inj (by show usz G + 1 = (n + 2) * M + 1; rw [hG, hM])
  obtain ⟨ζ, h1, h2⟩ := LibMuEll.mu_ell G (n + 2) M hU
  exact ⟨T, G, hpG, hG, ζ, h1, h2, red_hom G.K (n + 1) ζ h1,
    redP_hom G.K G.nozd n ζ h1 (ne_one_of_ord G n ζ h2)⟩

/-- **The residue field 𝔽_{2^f} of ℤ[ζ_ℓ].** -/
theorem res_field2 (n f : Nat) (hf : 1 ≤ f) (M : Nat) (hM : 2 ^ f = (n + 2) * M + 1) :
    ∃ T : Type, ∃ G : FFData T, G.p1 = 1 ∧ usz G + 1 = 2 ^ f ∧
      ∃ ζ : T, pw G.K ζ (n + 2) = G.K.one ∧ (∀ i, 0 < i → i < n + 2 → pw G.K ζ i ≠ G.K.one) ∧
      IsHom (cycR (n + 1)) G.K (red G.K (n + 1) ζ) ∧ IsHom (phiR n) G.K (redP G.K n ζ) := by
  obtain ⟨T, G, hpG, hG⟩ := LibFixFD.exact_ff2 f hf
  have hU : usz G = (n + 2) * M := Nat.succ.inj (by show usz G + 1 = (n + 2) * M + 1; rw [hG, hM])
  obtain ⟨ζ, h1, h2⟩ := LibMuEll.mu_ell G (n + 2) M hU
  exact ⟨T, G, hpG, hG, ζ, h1, h2, red_hom G.K (n + 1) ζ h1,
    redP_hom G.K G.nozd n ζ h1 (ne_one_of_ord G n ζ h2)⟩

end LibResField

#print axioms LibResField.res_field
#print axioms LibResField.res_field2

#print axioms LibResField.ne_one_of_ord
