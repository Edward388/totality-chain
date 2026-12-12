/-
  lang/Curve256Inert — T48, cycle 636: **y² = x³ + 4x² + 2x (256a) at the inert primes p ≡ 5, 7 (mod 8): a_p = c(p) = 0**,
  where c is the theta series of the ℚ(√−2) Hecke character α ↦ α on the class H8 (HeckeMult8).
    curve256_inert   Σ_x χ_p(x³ + 4x² + 2x) = −(c(p)).1 = 0 and (c(p)).2 = 0      (Chi2.cm2_mod8, Sq2Inert8.cw8_zero)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Chi2
import lang.Sq2Inert8

namespace Curve256Inert

open FTAChain ZMod YMChain FiniteRecChain QChar SqCount

theorem curve256_inert (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Nat)
    (hp : 2 * m + 1 + 1 + 1 = 8 * k + 5 ∨ 2 * m + 1 + 1 + 1 = 8 * k + 7) :
    sumK LibInt.intR (fun x => chi m ((K m).mul x ((K m).add ((K m).add ((K m).mul x x) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) x)) ((K m).add (K m).one (K m).one)))) (ConicSum.L m)
      = -(HeckeMult8.cw8 (fun z => z) (2 * m + 1 + 1 + 1)).1 ∧ (HeckeMult8.cw8 (fun z => z) (2 * m + 1 + 1 + 1)).2 = 0 := by
  have hc : Int.ofNat (2 * m + 1 + 1 + 1) = 8 * Int.ofNat k + 5 ∨ Int.ofNat (2 * m + 1 + 1 + 1) = 8 * Int.ofNat k + 7 := by
    rcases hp with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  rw [cm2_mod8 m hpr k hp, Sq2Inert8.cw8_zero _ _ _ hc]
  exact ⟨rfl, rfl⟩

end Curve256Inert

#print axioms Curve256Inert.curve256_inert
