/-
  lang/SexticInert — T43, cycle 112: the sextic twists y² = x³ + D (D ∈ 𝔽_p^×) at inert primes p ≡ 2 (mod 3), over 𝔽_{p²}.

  For p ≡ 2 (mod 3) every D ∈ 𝔽_p is a cube s³ (s = D^e, 3e = 2(p − 1) + 1: CMEisen), and s is a square in 𝔽_{p²}, so
    psi_twist_inert    ψ_{𝔽_{p²}}(D) = ψ_{𝔽_{p²}}(1) = 2p                     (FinCubic.psi_scale)
    sextic_hd_inert    −ψ_{𝔽_{p²}}(D) = ψ_{𝔽_p}(D)² − 2p,  ψ_{𝔽_p}(D) = 0       (SexticFamily.psi_inert)
  The Frobenius-square identity for every sextic twist at the inert primes of ℚ(√−3).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CubicSuper2
import lang.FamilyFq

namespace SexticInert

open FTAChain ZMod YMChain FiniteRecChain

theorem psi_twist_inert (k c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1))
    (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    FinCubic.psi (Fq2Inst.ffq k hpr n hn) (D, (ring (2 * k + 1 + 1)).zero) = Int.ofNat (2 * (2 * k + 1 + 1 + 1)) := by
  match CubicSuper2.e_form k c hc with
  | ⟨e, he⟩ =>
    have he' : 3 * e = 2 * (2 * k + 1 + 1) + 1 := he
    match (⟨Frobenius.pw (ring (2 * k + 1 + 1)) D e, CMEisen.inv_cube (2 * k + 1) hpr e he' D⟩ : ∃ s, Frobenius.pw (ring (2 * k + 1 + 1)) s 3 = D) with
    | ⟨s, hs3⟩ =>
      have hs0 : s ≠ (ring (2 * k + 1 + 1)).zero := fun h0 => hD (by rw [← hs3, h0]; exact HasseCM.pw_zero_succ (ring (2 * k + 1 + 1)) 2)
      have ht0 : (s, (ring (2 * k + 1 + 1)).zero) ≠ (Fq2.G2 (2 * k + 1) n).zero := fun h0 => hs0 (congrArg Prod.fst h0)
      have hD' : (D, (ring (2 * k + 1 + 1)).zero) = (Fq2Inst.ffq k hpr n hn).K.mul (Fq2Inst.ffq k hpr n hn).K.one (FinCubic.cube (Fq2Inst.ffq k hpr n hn) (s, (ring (2 * k + 1 + 1)).zero)) := by
        rw [(Fq2Inst.ffq k hpr n hn).K.one_mul]
        show (D, (ring (2 * k + 1 + 1)).zero) = (Fq2.G2 (2 * k + 1) n).mul (s, (ring (2 * k + 1 + 1)).zero) ((Fq2.G2 (2 * k + 1) n).mul (s, (ring (2 * k + 1 + 1)).zero) (s, (ring (2 * k + 1 + 1)).zero))
        rw [Fq2.embed_mul, Fq2.embed_mul]
        apply Prod.ext
        · show D = (ring (2 * k + 1 + 1)).mul s ((ring (2 * k + 1 + 1)).mul s s)
          rw [← hs3]; show (ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul ((ring (2 * k + 1 + 1)).mul (ring (2 * k + 1 + 1)).one s) s) s = _; lib_ring
        · rfl
      have hchi : FinField.chi (Fq2Inst.ffq k hpr n hn) (s, (ring (2 * k + 1 + 1)).zero) = 1 := by
        apply FinField.chi_one_of _ _ ht0
        show Frobenius.pw (Fq2.G2 (2 * k + 1) n) (s, (ring (2 * k + 1 + 1)).zero) (Fq2Inst.ffq k hpr n hn).h = (Fq2.G2 (2 * k + 1) n).one
        rw [CubicSuper2.h_eq k hpr n hn, QuadFrob.pw_embed (2 * k + 1) n,
          show (2 * k + 1 + 1 + 1 + 1) * (k + 1) = (2 * k + 1 + 1) * (k + 2) by lib_nat, ← TwoPower.pwpow,
          ZMod.unit_pow (2 * k + 1) hpr _ hs0, TwoPower.pwone]
        rfl
      rw [hD', FinCubic.psi_scale (Fq2Inst.ffq k hpr n hn) _ _ ht0, hchi, CubicSuper2.cubic_super2 k c hc hpr n hn]
      show 1 * Int.ofNat (2 * (2 * k + 1 + 1 + 1)) = _
      exact LibInt.intR.one_mul _

/-- **Sextic twists at inert p ≡ 2 (mod 3): −ψ_{p²}(D) = ψ_p(D)² − 2p.** -/
theorem sextic_hd_inert (k c : Nat) (hc : 2 * k + 1 + 1 + 1 + 1 = 3 * c) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = (2 * k + 1 + 1 + 1))
    (n : Zp (2 * k + 1 + 1)) (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (D : Zp (2 * k + 1 + 1)) (hD : D ≠ (ring (2 * k + 1 + 1)).zero) :
    -FinCubic.psi (Fq2Inst.ffq k hpr n hn) (D, (ring (2 * k + 1 + 1)).zero) = CubicJacob.psi k D * CubicJacob.psi k D + -2 * Int.ofNat (2 * k + 1 + 1 + 1) := by
  match CubicSuper2.e_form k c hc with
  | ⟨e, he⟩ =>
    rw [psi_twist_inert k c hc hpr n hn D hD, SexticFamily.psi_inert k hpr e he D]
    show -(2 * Int.ofNat (2 * k + 1 + 1 + 1)) = _
    lib_int

end SexticInert

#print axioms SexticInert.psi_twist_inert
#print axioms SexticInert.sextic_hd_inert
