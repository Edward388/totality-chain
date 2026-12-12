/-
  lang/EisRhoF — T49 (symbols at a prime, step 2): **Eisenstein's reciprocity at the primes above q, with the
  symbols computed**. For a ring map ρ : E → F into a ring without zero divisors with decidable equality and
  ρ(u) ≠ 1 (F the residue field of a prime 𝔮 above q), every ℓ-th root of unity ρ(τ(g^i) Y) is a power
  ρ(τ(g^i) u)^(s_i), with s_i found by a decidable search (no choice), and for a primary prime α of norm p
    ρ(u)^(Σ_(i<ℓ−1) s_i) = ρ(u)^(k_1 (ℓ−1)),      u^(k_1) = (q^(−e)/α)_ℓ.
    tau_pw_one   Y^ℓ = 1 ⇒ ρ(τ(d) Y)^ℓ = 1
    tau_u_ne     ρ(u) ≠ 1 ⇒ ρ(τ(d) u) ≠ 1
    syF, sy_spec the symbol s_i of Y at ρ∘τ(g^i), and ρ(τ(g^i) Y) = ρ(τ(g^i) u)^(s_i)
    rho_G_field  ρ(G(Y)) = ρ(u)^(Σ_i s_i)
    eis_rho_field
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.EisRho
import lang.RootPick
import lib.RingTac

namespace EisRhoF

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

section Field

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : pw (ring (n + 1)) g (n + 1) = (ring (n + 1)).one)
  {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
  (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)
  (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
  (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (hu1 : ρ (CycUnit.u K (n + 1)) ≠ F.one)

include hmul hone in
/-- **Y^ℓ = 1 ⇒ ρ(τ(d) Y)^ℓ = 1**. -/
theorem tau_pw_one (c d : Zp (n + 1)) (hcd : (ring (n + 1)).mul c d = (ring (n + 1)).one) (Y : CycRing.C K (n + 1))
    (hY : pw (CycRing.cyc K (n + 1)) Y (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) :
    pw F (ρ (CycTau.tau K (n + 1) d Y)) (n + 1 + 1) = F.one := by
  rw [← CycTau.hom_pw (CycRing.cyc K (n + 1)) F ρ hmul hone,
    ← CycTau.hom_pw (CycRing.cyc K (n + 1)) (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) d)
      (CycTau.tau_mul K (n + 1) c d hcd) (CycTau.tau_one K (n + 1) c d hcd),
    hY, CycTau.tau_one K (n + 1) c d hcd, hone]

include hmul hone hu1 in
/-- **ρ(u) ≠ 1 ⇒ ρ(τ(d) u) ≠ 1**. -/
theorem tau_u_ne (c d : Zp (n + 1)) (hcd : (ring (n + 1)).mul c d = (ring (n + 1)).one) :
    ρ (CycTau.tau K (n + 1) d (CycUnit.u K (n + 1))) ≠ F.one := fun e => by
  have h := SymRho.rho_tau_u K n F ρ hmul hone c d hcd 1
  rw [e, TwoPower.pwone, TwoPower.pwone] at h
  exact hu1 ((F.one_mul _).symm.trans h.symm)

/-- the symbol of Y at ρ∘τ(g^i). -/
def syF (Y : CycRing.C K (n + 1)) (i : Nat) : Nat :=
  RootPick.fp F dec (ρ (CycTau.tau K (n + 1) (SymG.dI n g i) Y))
    (ρ (CycTau.tau K (n + 1) (SymG.dI n g i) (CycUnit.u K (n + 1)))) (n + 1 + 1)

include hg hmul hone hK h10 hpr hu1 in
/-- **ρ(τ(g^i) Y) = ρ(τ(g^i) u)^(s_i)** for Y^ℓ = 1. -/
theorem sy_spec (Y : CycRing.C K (n + 1))
    (hY : pw (CycRing.cyc K (n + 1)) Y (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) (i : Nat) :
    ρ (CycTau.tau K (n + 1) (SymG.dI n g i) Y)
      = pw F (ρ (CycTau.tau K (n + 1) (SymG.dI n g i) (CycUnit.u K (n + 1)))) (syF K n g F ρ dec Y i) :=
  RootPick.root_pick F dec hK h10 n hpr _
    (tau_pw_one K n F ρ hmul hone _ _ (SymG.cd_one n g hg i) _ (CycUnit.u_ell K (n + 1)))
    (tau_u_ne K n F ρ hmul hone hu1 _ _ (SymG.cd_one n g hg i))
    _ (tau_pw_one K n F ρ hmul hone _ _ (SymG.cd_one n g hg i) Y hY)

include hg hmul hone hK h10 hpr hu1 in
/-- **ρ(G(Y)) = ρ(u)^(Σ_i s_i)** with the computed symbols. -/
theorem rho_G_field (Y : CycRing.C K (n + 1))
    (hY : pw (CycRing.cyc K (n + 1)) Y (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) :
    ρ (SymG.G K n g Y) = pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (syF K n g F ρ dec Y) (n + 1)) :=
  SymRho.rho_G K n g hg F ρ hmul hone Y _ (sy_spec K n g hg F ρ hmul hone hK h10 dec hpr hu1 Y hY)

end Field

/-- **Eisenstein's reciprocity at the primes above q**: the computed symbols s_i of a primary prime α of norm p
    satisfy ρ(u)^(Σ s_i) = ρ(u)^(k_1(ℓ−1)). -/
theorem eis_rho_field (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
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
    (hone : ρ (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one = F.one)
    (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hu1 : ρ (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) ≠ F.one) :
    pw F (ρ (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)))
        (SymRho.sumN (syF (ring (k' + 1)) (ms + 1 + 1) gl F ρ dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
          (ms + 1 + 1 + 1))
      = pw F (ρ (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))) ((1 * k 1) * (ms + 1 + 1 + 1)) := by
  have hU := EisAlpha.unit_alpha k' hq (ms + 1 + 1) (j + 1 + 1 + 1) hℓ hp α iv h' hNα
  have hcd : (ring (ms + 1 + 1 + 1)).mul (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
      (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
      = (ring (ms + 1 + 1 + 1)).one := by
    have hf := NthEis.fermat_unit (ms + 1 + 1) hℓ _ hc0
    have h2 : (ring (ms + 1 + 1 + 1)).mul (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
        (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
        = pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1 + 1) := by
      show _ = (ring (ms + 1 + 1 + 1)).mul (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
        (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
      lib_ring
    exact h2.trans hf
  have hY := SymY.Y_ell (ms + 1 + 1 + 1) k' hq _ _ hcd rfl e (EisAlpha.q_order (ms + 1 + 1) (k' + 1 + 1) e M hqn) M hqn _ hU
  exact EisRho.eis_rho j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0 k' hq hq2 e hQ M hqn hp s hs k hk gl hgl hc0 hprim
    F ρ hmul hone _ (sy_spec (ring (k' + 1)) (ms + 1 + 1) gl hgl.1 F ρ hmul hone hK h10 dec hℓ hu1 _ hY)

end EisRhoF

#print axioms EisRhoF.tau_pw_one
#print axioms EisRhoF.tau_u_ne
#print axioms EisRhoF.sy_spec
#print axioms EisRhoF.rho_G_field
#print axioms EisRhoF.eis_rho_field
