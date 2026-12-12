/-
  lang/EisConj — T49 (assembly tool): **the computed symbol of a conjugate**.
  For d ≠ 0, φ_u(σ_d α) = τ_d φ_u(α) (SymB1.phz_gsig_tau), τ_d commutes with powers (SymG.tau_pw),
  G(τ_d W) = G(W)^(d^(ℓ−2)) (SymB1.G_tau_ne) and ρ(G Y) = ρ(u)^(Σ s_i) (EisRhoF.rho_G_field); so the symbol of σ_d α
  is the symbol of α raised to d^(ℓ−2) = d⁻¹.
    sym_conj
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisRhoF
import lang.SymB1

namespace EisConj

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

/-- **ρ(u)^(S(σ_d α)) = (ρ(u)^(S(α)))^(d^(ℓ−2))** for the computed symbols S = Σ_i s_i of φ_u(·)^M. -/
theorem sym_conj {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : OrdMul.Ord (ring (n + 1)) g (n + 1))
    (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)
    {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
    (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)
    (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T) (hu1 : ρ (CycUnit.u K (n + 1)) ≠ F.one)
    (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero) (α : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
      (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) :
    pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (EisRhoF.syF K n g F ρ dec (pw (CycRing.cyc K (n + 1))
      (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) d α)) M)) (n + 1))
    = pw F (pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (EisRhoF.syF K n g F ρ dec (pw (CycRing.cyc K (n + 1))
      (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M)) (n + 1))) (pw (ring (n + 1)) d n).val := by
  have hcd := SymB1.inv_ne n hℓ d hd
  have hY' : pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) d (pw (CycRing.cyc K (n + 1))
      (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M)) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one := by
    rw [← SymG.tau_pw K n _ d hcd _ (n + 1 + 1), hY, CycTau.tau_one K (n + 1) _ d hcd]
  rw [SymB1.phz_gsig_tau K n hℓ d hd α, ← SymG.tau_pw K n _ d hcd _ M,
    ← EisRhoF.rho_G_field K n g hg.1 F ρ hmul hone hK h10 dec hℓ hu1 _ hY',
    SymB1.G_tau_ne K n g hg hℓ d hd _ hY, CycTau.hom_pw (CycRing.cyc K (n + 1)) F ρ hmul hone,
    EisRhoF.rho_G_field K n g hg.1 F ρ hmul hone hK h10 dec hℓ hu1 _ hY]

end EisConj

#print axioms EisConj.sym_conj
