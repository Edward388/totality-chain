/-
  lang/EisRho — T49 (general ℓ ≥ 5): **Eisenstein's reciprocity read in a residue field**. For a primary prime
  element α of norm p and any ring map ρ : 𝔽_q[C_ℓ]/(N) → F, if s_i is the symbol of φ_u(α)^M at the conjugate
  ρ∘τ(g^i) (i.e. ρ(τ(g^i)(φ_u(α)^M)) = ρ(τ(g^i) u)^(s_i)), then
    ρ(u)^(Σ_(i<ℓ−1) s_i) = ρ(u)^(k_1 (ℓ−1)),      u^(k_1) = (q^(−e)/α)_ℓ:
  the product of the ℓ-th power symbols of α at all the primes above q (each counted f times) is (q^(−e)/α)^(ℓ−1).
    eis_rho
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisAlphaFin
import lang.SymRho

namespace EisRho

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

/-- **the symbols of α at the conjugate primes multiply to (q^(−e)/α)^(ℓ−1)**. -/
theorem eis_rho (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1))
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (h0 : RedP2.red (j + 1) Mp (ConjUnit.Y Mp (ms + 1 + 1 + 1) (TeichN.psiN (j + 1) Mp (ms + 1) (t + 1) g) α
        (ring (ms + 1 + 1 + 1)).one) = (ring (j + 1 + 1)).zero)
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hq2 : k' + 1 + 1 ≠ 2) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (hprim : PrimAlpha1.Prim (ms + 1 + 1) α)
    {T : Type} (F : CRing T) (ρ : CycRing.C (ring (k' + 1)) (ms + 1 + 1 + 1) → T)
    (hmul : ∀ x y, ρ ((CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).mul x y) = F.mul (ρ x) (ρ y))
    (hone : ρ (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one = F.one) (sy : Nat → Nat)
    (hsy : ∀ i, ρ (CycTau.tau (ring (k' + 1)) (ms + 1 + 1 + 1) (SymG.dI (ms + 1 + 1) gl i)
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
      = pw F (ρ (CycTau.tau (ring (k' + 1)) (ms + 1 + 1 + 1) (SymG.dI (ms + 1 + 1) gl i) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)))) (sy i)) :
    pw F (ρ (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))) (SymRho.sumN sy (ms + 1 + 1 + 1))
      = pw F (ρ (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))) ((1 * k 1) * (ms + 1 + 1 + 1)) := by
  have h1 := SymRho.rho_G (ring (k' + 1)) (ms + 1 + 1) gl hgl.1 F ρ hmul hone _ sy hsy
  rw [EisAlphaFin.eis_alpha_fin j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0 k' hq hq2 e hQ M hqn hp s hs k hk gl hgl hc0 hprim] at h1
  rw [CycTau.hom_pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) F ρ hmul hone,
    CycTau.hom_pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) F ρ hmul hone, TwoPower.pwpow] at h1
  exact h1.symm

end EisRho

#print axioms EisRho.eis_rho
