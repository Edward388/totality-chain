/-
  lang/FamilyFq — T43, cycle 110: the quartic twists y² = x³ + Dx (D ∈ 𝔽_p^×) over 𝔽_{p²} = 𝔽_p[√n].

  φ_q(a) = Σ_{x ∈ 𝔽_q} χ(x(x² + a)). In 𝔽_{p²}, −D is a square τ² (every element of 𝔽_p is), so φ(D) = χ(τ) φ(−1)
  (FinConic.phi_scale), and τ^((p²−1)/2) = ((−D)^((p−1)/2))^((p+1)/2):
    family_scale     ∃ τ ≠ 0, φ_{p²}(D) = χ(τ) φ_{p²}(−1),  τ^h = ((−D)^((p−1)/2))^((p+1)/2)
    family_inert     p ≡ 3 (mod 4):  φ_{p²}(D) = φ_{p²}(−1)              ((p + 1)/2 even)
    family_split     p ≡ 1 (mod 4):  φ_{p²}(D) = χ_p(−D) φ_{p²}(−1)       ((p + 1)/2 odd)
  The twist by D over 𝔽_{p²} is the twist by the quartic-residue sign of D, the base change of the quartic character.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.EveryPrime
import lang.SplitHasse
import lang.CubicSuper2

namespace FamilyFq

open FTAChain ZMod YMChain FiniteRecChain Quad

theorem h_two (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) : (Fq2Inst.ffq k hpr n hn).h = 2 * ((k + 1) * (k + 2)) := by
  rw [CubicSuper2.h_eq k hpr n hn]; lib_nat

theorem family_scale (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1)) (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    ∃ τ, τ ≠ (Fq2.G2 (2 * k + 1) n).zero ∧
      FinConic.phi (Fq2Inst.ffq k hpr n hn) (D, (ring (2 * k + 1 + 1)).zero) = FinField.chi (Fq2Inst.ffq k hpr n hn) τ * FinConic.phi (Fq2Inst.ffq k hpr n hn) ((Fq2.G2 (2 * k + 1) n).neg (Fq2.G2 (2 * k + 1) n).one) ∧
      Frobenius.pw (Fq2.G2 (2 * k + 1) n) τ (Fq2Inst.ffq k hpr n hn).h = (Frobenius.pw (ring (2 * k + 1 + 1)) (Frobenius.pw (ring (2 * k + 1 + 1)) ((ring (2 * k + 1 + 1)).neg D) (k + 1)) (k + 2), (ring (2 * k + 1 + 1)).zero) := by
  have hnD : (ring (2 * k + 1 + 1)).neg D ≠ (ring (2 * k + 1 + 1)).zero := fun e => hD (by rw [← DetChain.neg_neg' (ring (2 * k + 1 + 1)) D, e]; exact (DetChain.neg_unique (ring (2 * k + 1 + 1)) _ _ ((ring (2 * k + 1 + 1)).zero_add _)).symm)
  have hc0 : ((ring (2 * k + 1 + 1)).neg D, (ring (2 * k + 1 + 1)).zero) ≠ (Fq2.G2 (2 * k + 1) n).zero := fun e => hnD (congrArg Prod.fst e)
  have hch : Frobenius.pw (Fq2Inst.ffq k hpr n hn).K ((ring (2 * k + 1 + 1)).neg D, (ring (2 * k + 1 + 1)).zero) (Fq2Inst.ffq k hpr n hn).h = (Fq2Inst.ffq k hpr n hn).K.one := by
    show Frobenius.pw (Fq2.G2 (2 * k + 1) n) ((ring (2 * k + 1 + 1)).neg D, (ring (2 * k + 1 + 1)).zero) (Fq2Inst.ffq k hpr n hn).h = _
    rw [CubicSuper2.h_eq k hpr n hn, QuadFrob.pw_embed (2 * k + 1) n,
      show (2 * k + 1 + 1 + 1 + 1) * (k + 1) = (2 * k + 1 + 1) * (k + 2) by lib_nat, ← TwoPower.pwpow,
      ZMod.unit_pow (2 * k + 1) hpr _ hnD, TwoPower.pwone]
    rfl
  match (Fq2Inst.ffq k hpr n hn).euler_hard _ hch with
  | ⟨τ, hτ⟩ =>
    have hτ' : (Fq2.G2 (2 * k + 1) n).mul τ τ = ((ring (2 * k + 1 + 1)).neg D, (ring (2 * k + 1 + 1)).zero) := hτ
    have hτ0 : τ ≠ (Fq2.G2 (2 * k + 1) n).zero := fun e => hc0 (by rw [← hτ', e]; exact DetChain.mul_zero (Fq2.G2 (2 * k + 1) n) _)
    refine ⟨τ, hτ0, ?_, ?_⟩
    · have e : (D, (ring (2 * k + 1 + 1)).zero) = (Fq2Inst.ffq k hpr n hn).K.mul ((Fq2.G2 (2 * k + 1) n).neg (Fq2.G2 (2 * k + 1) n).one) ((Fq2Inst.ffq k hpr n hn).K.mul τ τ) := by
        show (D, (ring (2 * k + 1 + 1)).zero) = (Fq2.G2 (2 * k + 1) n).mul ((Fq2.G2 (2 * k + 1) n).neg (Fq2.G2 (2 * k + 1) n).one) ((Fq2.G2 (2 * k + 1) n).mul τ τ)
        rw [hτ']
        apply Prod.ext
        · show D = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) ((ring (2 * k + 1 + 1)).neg D)) ((ring (2 * k + 1 + 1)).mul n ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).zero) (ring (2 * k + 1 + 1)).zero)); lib_ring
        · show (ring (2 * k + 1 + 1)).zero = (ring (2 * k + 1 + 1)).add ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (ring (2 * k + 1 + 1)).zero) ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).zero) ((ring (2 * k + 1 + 1)).neg D)); lib_ring
      rw [e]
      exact FinConic.phi_scale (Fq2Inst.ffq k hpr n hn) _ τ hτ0
    · rw [h_two k hpr n hn, ← TwoPower.pwpow,
        show Frobenius.pw (Fq2.G2 (2 * k + 1) n) τ 2 = (Fq2.G2 (2 * k + 1) n).mul τ τ by show (Fq2.G2 (2 * k + 1) n).mul ((Fq2.G2 (2 * k + 1) n).mul (Fq2.G2 (2 * k + 1) n).one τ) τ = _; rw [(Fq2.G2 (2 * k + 1) n).one_mul],
        hτ', QuadFrob.pw_embed (2 * k + 1) n, ← TwoPower.pwpow]

theorem family_inert (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j) + 1 + 1 + 1)) (n : Zp (2 * (2 * j) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) n (2 * j + 1) = (ring (2 * (2 * j) + 1 + 1)).neg (ring (2 * (2 * j) + 1 + 1)).one) (D : Zp (2 * (2 * j) + 1 + 1)) (hD : D ≠ (ring (2 * (2 * j) + 1 + 1)).zero) :
    FinConic.phi (Fq2Inst.ffq (2 * j) hpr n hn) (D, (ring (2 * (2 * j) + 1 + 1)).zero) = FinConic.phi (Fq2Inst.ffq (2 * j) hpr n hn) ((Fq2.G2 (2 * (2 * j) + 1) n).neg (Fq2.G2 (2 * (2 * j) + 1) n).one) := by
  have hnD : (ring (2 * (2 * j) + 1 + 1)).neg D ≠ (ring (2 * (2 * j) + 1 + 1)).zero := fun e => hD (by rw [← DetChain.neg_neg' (ring (2 * (2 * j) + 1 + 1)) D, e]; exact (DetChain.neg_unique (ring (2 * (2 * j) + 1 + 1)) _ _ ((ring (2 * (2 * j) + 1 + 1)).zero_add _)).symm)
  match family_scale (2 * j) hpr n hn D hD with
  | ⟨τ, hτ0, hphi, hpow⟩ =>
    have he : Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) (Frobenius.pw (ring (2 * (2 * j) + 1 + 1)) ((ring (2 * (2 * j) + 1 + 1)).neg D) (2 * j + 1)) (2 * j + 2) = (ring (2 * (2 * j) + 1 + 1)).one := by
      cases Euler.euler_pm (2 * j) hpr _ hnD with
      | inl h => rw [h, TwoPower.pwone]
      | inr h => rw [h, show 2 * j + 2 = 2 * (j + 1) by lib_nat, SplitHasse.negone_even]
    rw [he] at hpow
    rw [hphi, FinField.chi_one_of _ τ hτ0 hpow]
    lib_int

theorem family_split (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * j + 1) + 1 + 1 + 1)) (n : Zp (2 * (2 * j + 1) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * j + 1) + 1 + 1)) n (2 * j + 1 + 1) = (ring (2 * (2 * j + 1) + 1 + 1)).neg (ring (2 * (2 * j + 1) + 1 + 1)).one) (D : Zp (2 * (2 * j + 1) + 1 + 1)) (hD : D ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero) :
    FinConic.phi (Fq2Inst.ffq (2 * j + 1) hpr n hn) (D, (ring (2 * (2 * j + 1) + 1 + 1)).zero) = QChar.chi (2 * j + 1) ((ring (2 * (2 * j + 1) + 1 + 1)).neg D) * FinConic.phi (Fq2Inst.ffq (2 * j + 1) hpr n hn) ((Fq2.G2 (2 * (2 * j + 1) + 1) n).neg (Fq2.G2 (2 * (2 * j + 1) + 1) n).one) := by
  have hnD : (ring (2 * (2 * j + 1) + 1 + 1)).neg D ≠ (ring (2 * (2 * j + 1) + 1 + 1)).zero := fun e => hD (by rw [← DetChain.neg_neg' (ring (2 * (2 * j + 1) + 1 + 1)) D, e]; exact (DetChain.neg_unique (ring (2 * (2 * j + 1) + 1 + 1)) _ _ ((ring (2 * (2 * j + 1) + 1 + 1)).zero_add _)).symm)
  match family_scale (2 * j + 1) hpr n hn D hD with
  | ⟨τ, hτ0, hphi, hpow⟩ =>
    rw [hphi]
    cases Euler.euler_pm (2 * j + 1) hpr _ hnD with
    | inl h =>
      rw [h, TwoPower.pwone] at hpow
      rw [FinField.chi_one_of _ τ hτ0 hpow, QChar.chi_one_of (2 * j + 1) _ hnD h]
    | inr h =>
      rw [h, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by lib_nat, TwoPower.negone_odd' (2 * (2 * j + 1) + 1) (j + 1)] at hpow
      have hne : Frobenius.pw (Fq2Inst.ffq (2 * j + 1) hpr n hn).K τ (Fq2Inst.ffq (2 * j + 1) hpr n hn).h ≠ (Fq2Inst.ffq (2 * j + 1) hpr n hn).K.one := fun e =>
        QChar.ne_pm (2 * j + 1) (congrArg Prod.fst (hpow.symm.trans e))
      have hne' : Frobenius.pw (ring (2 * (2 * j + 1) + 1 + 1)) ((ring (2 * (2 * j + 1) + 1 + 1)).neg D) (2 * j + 1 + 1) ≠ (ring (2 * (2 * j + 1) + 1 + 1)).one := fun e => QChar.ne_pm (2 * j + 1) (h.symm.trans e)
      rw [FinField.chi_neg_of _ τ hτ0 hne, QChar.chi_neg_of (2 * j + 1) _ hnD hne']

end FamilyFq

#print axioms FamilyFq.h_two
#print axioms FamilyFq.family_scale
#print axioms FamilyFq.family_inert
#print axioms FamilyFq.family_split
