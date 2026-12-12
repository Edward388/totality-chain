/-
  lang/CycRho — T49 (every prime ℓ = k + 2 ≥ 3, q ≠ ℓ, p): **the residue-field form of CycSym2**. For any ring map
  ρ : 𝔽_q[ζ_ℓ] → F (e.g. onto the residue field of a prime 𝔮 | q, |F| = q^f = ℓM + 1) put sym(x) = ρ(x)^M, the ℓ-th power
  residue symbol (x/𝔮)_ℓ. Then
    sym_mul        sym(xy) = sym(x) sym(y)
    cyc_recip_rho  ρ(χ_p(q))^(−f) = sym(A) · sym(J(ψ, ψ)) · sym(J(ψ̄, ψ̄))
  i.e. χ_p(q)^(−f) = (A/𝔮)(J/𝔮)(J̄/𝔮) for the primary A ∈ ℤ[C_ℓ] (CycPrim).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CycSym2

namespace CycRho

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

section Gen
variable {R F : Type} (E : CRing R) (K : CRing F) (ρ : R → F)
  (hmul : ∀ a b, ρ (E.mul a b) = K.mul (ρ a) (ρ b))

/-- the symbol ρ(x)^M. -/
def sym (M : Nat) (x : R) : F := pw K (ρ x) M

include hmul in
theorem sym_mul (M : Nat) (x y : R) : sym K ρ M (E.mul x y) = K.mul (sym K ρ M x) (sym K ρ M y) := by
  unfold sym
  rw [hmul, Frobenius.pw_mul]

end Gen

/-- **χ_p(q)^(−f) = (A/𝔮)(J/𝔮)(J̄/𝔮)**. -/
theorem cyc_recip_rho {F : Type} (K : CRing F) (k j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (t : Nat) (hk : 1 ≤ k) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 1 + 1) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (f : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ f = (k + 2) * M + 1)
    (ρ' : CycRing.C (ring (k' + 1)) (k + 1) → F)
    (hmul' : ∀ a b, ρ' ((CycRing.cyc (ring (k' + 1)) (k + 1)).mul a b) = K.mul (ρ' a) (ρ' b))
    (hone' : ρ' (CycRing.cyc (ring (k' + 1)) (k + 1)).one = K.one) :
    ρ' (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1))
        (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one) (j + 1))) =
      K.mul (sym K ρ' M
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (k + 1)) (k + 1) (CycUnit.u (ring (k' + 1)) (k + 1))
            (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)))
        (K.mul (sym K ρ' M
            (J2 (CycRing.cyc (ring (k' + 1)) (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)))
              (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)))))
          (sym K ρ' M
            (J2 (CycRing.cyc (ring (k' + 1)) (k + 1)) j
              (fun x => CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (iv j x))
              (fun x => CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (iv j x))))) := by
  rw [CycSym2.cyc_recip_J k j g hpr hg t hk hℓ hN k' hq f hQ M hqn,
    JprHom.map_pw (CycRing.cyc (ring (k' + 1)) (k + 1)) K ρ' hmul' hone', ← sym_mul _ K ρ' hmul' M, ← sym_mul _ K ρ' hmul' M]
  rfl

end CycRho

#print axioms CycRho.sym_mul
#print axioms CycRho.cyc_recip_rho
