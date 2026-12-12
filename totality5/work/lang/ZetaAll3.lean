/-
  lang/ZetaAll3 — T43, cycle 191: the local zeta function of y² = x³ + 1 at every prime p > 3, over every field of order p^N.

    mod3_cases     m = 3t, 3t + 1 or 3t + 2
    split_seq3     2 Re π^N = s(2x, x² + 3y²) N        (ℤ[√−3])
    psi_p_inert    ψ_p(1) = 0 at p ≡ 2 (mod 3)
    zeta_all3      for p = 2m + 3 > 3 prime and F of order p^(N+1), characteristic p, ker(ℤ → F) = pℤ:
                   −ψ_F(1) = s(a_p, p)(N + 1),   a_p = −ψ_p(1)

  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.ZetaAll
import lang.FinPow3
import lang.InertPow3
import lang.InertOdd3

namespace ZetaAll3

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor EisenFactor ZetaAll
open LibRing (castZ castN)

theorem mod3_cases : ∀ m : Nat, (∃ t, m = 3 * t) ∨ (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 => by
    rcases mod3_cases m with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inr (Or.inl ⟨t, by rw [ht]⟩)
    · exact Or.inr (Or.inr ⟨t, by rw [ht]⟩)
    · exact Or.inl ⟨t + 1, by rw [ht]; lib_nat⟩

theorem split_seq3 (x y : Int) : ∀ N, 2 * (epow ⟨x, y⟩ N).re = s (2 * x) (x * x + 3 * (y * y)) N
  | 0 => rfl
  | 1 => by show 2 * (1 * x - 3 * (0 * y)) = 2 * x; lib_int
  | N + 2 => by
    rw [ZetaRec.trace_rec3, split_seq3 x y (N + 1), split_seq3 x y N]; rfl

theorem psi_p_inert (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (3 * t + 1) + 1 + 1 + 1) :
    FinCubic.psi (FinField.ffp (3 * t + 1) hpr) (FinField.ffp (3 * t + 1) hpr).K.one = 0 :=
  InertOdd3.psi_zero_q2 (FinField.ffp (3 * t + 1) hpr) (4 * t + 3) (show 3 * (4 * t + 3) = 4 * (3 * t + 1 + 1) + 1 by lib_nat)

variable {R : Type} [DecidableEq R]

/-- **The local zeta function of y² = x³ + 1 at every prime p > 3.** -/
theorem zeta_all3 (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (2 * m + 1 + 1 + 1) ≠ 3) (F : FinField.FF R)
    (hchar : nsm F.K (2 * m + 1 + 1 + 1) F.K.one = F.K.zero)
    (hcast : ∀ z : Int, castZ F.K z = F.K.zero → ∃ w, z = Int.ofNat (2 * m + 1 + 1 + 1) * w)
    (N : Nat) (hq : Int.ofNat (2 * F.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1)) :
    -(FinCubic.psi F F.K.one) = s (-(FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one)) (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) := by
  rcases mod3_cases m with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    subst ht
    cases hpr 3 ⟨2 * t + 1, by lib_nat⟩ with
    | inl e => exact Nat.noConfusion (Nat.succ.inj e)
    | inr e =>
      cases t with
      | zero => exact h3 rfl
      | succ t => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show 2 * (3 * (t + 1)) + 1 + 1 + 1 = (6 * t + 5) + 1 + 1 + 1 + 1 by lib_nat).symm.trans e.symm))))
  · subst ht
    rw [psi_p_inert t hpr, show (-0 : Int) = 0 from rfl]
    cases EveryPrime.nat_even_odd (N + 1) with
    | inl h2 =>
      match h2 with
      | ⟨M, hM⟩ =>
        rw [hM] at hq ⊢
        rw [InertPow3.inert_pow3 t hpr F M hq, (inert_seq _ M).1]; lib_int
    | inr h2 =>
      match h2 with
      | ⟨M, hM⟩ =>
        rw [hM] at hq ⊢
        rw [InertOdd3.inert_odd3 F t M hq, (inert_seq _ M).2]; rfl
  · subst ht
    match FinPow3.fin_pow3 t hpr F hchar hcast N hq with
    | ⟨x, y, hxy, _, hS1, hSF⟩ =>
      rw [hSF, hS1, ← hxy, show -(-2 * x) = 2 * x by lib_int, ← split_seq3]; lib_int

end ZetaAll3

#print axioms ZetaAll3.mod3_cases
#print axioms ZetaAll3.split_seq3
#print axioms ZetaAll3.psi_p_inert
#print axioms ZetaAll3.zeta_all3
