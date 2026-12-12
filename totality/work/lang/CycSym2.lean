/-
  lang/CycSym2 — T49 (every prime ℓ = k + 2 ≥ 3, q ≠ ℓ, p): **the residue criterion with p = J(ψ, ψ)·J(ψ̄, ψ̄)**:
  over E = 𝔽_q[ζ_ℓ] = 𝔽_q[C_ℓ]/(N),
    cmap_psi, cmap_nsm, cmap_J2    coefficient reduction ℤ[ζ_ℓ] → 𝔽_q[ζ_ℓ] sends ψ, n·1 and Jacobi sums to the same objects
    pp_J                           p = J(ψ, ψ)·J(ψ̄, ψ̄) in 𝔽_q[ζ_ℓ]   (CycNorm over ℤ, then reduce)
    cyc_recip_J                    ψ_u(q^(−f)) = (φ_u(A)·J(ψ, ψ)·J(ψ̄, ψ̄))^M,   q^f = ℓM + 1
  Composed with a ring map ρ to the residue field of 𝔮 | q this reads χ_p(q)^(−f) = (A/𝔮)(J/𝔮)(J̄/𝔮).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycSym
import lang.CycNorm
import lang.CycCoef

namespace CycSym2

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

variable {R : Type} (K : CRing R) (k j : Nat) (g : Zp (j + 1 + 1))

theorem cmap_psi (x : Zp (j + 1 + 1)) :
    CycCoef.cmap K (k + 1) (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x) =
      CycChar.psi (j + 1) g (CycRing.cyc K (k + 1)) (CycUnit.u K (k + 1)) x := by
  unfold CycChar.psi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, ite_pos' _ _ hx]
    exact CycCoef.cmap_zero K (k + 1)
  · rw [ite_neg' _ _ hx, ite_neg' _ _ hx, CycCoef.cmap_pw, CycCoef.cmap_u]

theorem cmap_nsm : ∀ n, CycCoef.cmap K (k + 1) (nsm (CycRing.cyc LibInt.intR (k + 1)) n (CycRing.cyc LibInt.intR (k + 1)).one) =
    nsm (CycRing.cyc K (k + 1)) n (CycRing.cyc K (k + 1)).one
  | 0 => CycCoef.cmap_zero K (k + 1)
  | n + 1 => by
    show CycCoef.cmap K (k + 1) ((CycRing.cyc LibInt.intR (k + 1)).add (nsm (CycRing.cyc LibInt.intR (k + 1)) n (CycRing.cyc LibInt.intR (k + 1)).one)
      (CycRing.cyc LibInt.intR (k + 1)).one) = (CycRing.cyc K (k + 1)).add (nsm (CycRing.cyc K (k + 1)) n (CycRing.cyc K (k + 1)).one) (CycRing.cyc K (k + 1)).one
    rw [CycCoef.cmap_add, cmap_nsm n, CycCoef.cmap_one]

theorem cmap_J2 (χ μ : Zp (j + 1 + 1) → CycRing.C LibInt.intR (k + 1)) (χ' μ' : Zp (j + 1 + 1) → CycRing.C K (k + 1))
    (hχ : ∀ x, CycCoef.cmap K (k + 1) (χ x) = χ' x) (hμ : ∀ x, CycCoef.cmap K (k + 1) (μ x) = μ' x) :
    CycCoef.cmap K (k + 1) (J2 (CycRing.cyc LibInt.intR (k + 1)) j χ μ) = J2 (CycRing.cyc K (k + 1)) j χ' μ' := by
  rw [JprHom.j2_map (CycRing.cyc LibInt.intR (k + 1)) (CycRing.cyc K (k + 1)) (CycCoef.cmap K (k + 1)) j
    (CycCoef.cmap_add K (k + 1)) (CycCoef.cmap_zero K (k + 1)) (CycCoef.cmap_mul K (k + 1))]
  exact EisBridge.j2_congr _ j _ _ _ _ hχ hμ

/-- **p = J(ψ, ψ)·J(ψ̄, ψ̄) in K[ζ_ℓ]**. -/
theorem pp_J (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (t : Nat) (hk : 1 ≤ k) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 1 + 1) * (t + 1)) :
    Pp (CycRing.cyc K (k + 1)) j =
      (CycRing.cyc K (k + 1)).mul
        (J2 (CycRing.cyc K (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc K (k + 1)) (CycUnit.u K (k + 1)))
          (CycChar.psi (j + 1) g (CycRing.cyc K (k + 1)) (CycUnit.u K (k + 1))))
        (J2 (CycRing.cyc K (k + 1)) j (fun x => CycChar.psi (j + 1) g (CycRing.cyc K (k + 1)) (CycUnit.u K (k + 1)) (iv j x))
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc K (k + 1)) (CycUnit.u K (k + 1)) (iv j x))) := by
  have h := congrArg (CycCoef.cmap K (k + 1)) (CycNorm.cyc_norm j g hpr hg k t hk hℓ hN)
  rw [CycCoef.cmap_mul, cmap_J2 K k j _ _ _ _ (cmap_psi K k j g) (cmap_psi K k j g),
    cmap_J2 K k j _ _ _ _ (fun x => cmap_psi K k j g (iv j x)) (fun x => cmap_psi K k j g (iv j x)),
    NthEis.pp_nsm, cmap_nsm] at h
  rw [NthEis.pp_nsm]
  exact h.symm

/-- **χ_p(q)^(−f) = (A·J(ψ, ψ)·J(ψ̄, ψ̄))^M over 𝔽_q[ζ_ℓ]**. -/
theorem cyc_recip_J (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (t : Nat) (hk : 1 ≤ k) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 1 + 1) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (f : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ f = (k + 2) * M + 1) :
    CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1))
        (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ f) (ring (j + 1 + 1)).one) (j + 1)) =
      pw (CycRing.cyc (ring (k' + 1)) (k + 1))
        ((CycRing.cyc (ring (k' + 1)) (k + 1)).mul
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (k + 1)) (k + 1) (CycUnit.u (ring (k' + 1)) (k + 1))
            (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k))
          ((CycRing.cyc (ring (k' + 1)) (k + 1)).mul
            (J2 (CycRing.cyc (ring (k' + 1)) (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)))
              (CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1))))
            (J2 (CycRing.cyc (ring (k' + 1)) (k + 1)) j
              (fun x => CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (iv j x))
              (fun x => CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1)) (iv j x))))) M := by
  rw [← pp_J (ring (k' + 1)) k j g hpr hg t hk hℓ hN]
  exact CycSym.cyc_recip_fq j g hpr hg k t hℓ hN k' hq f hQ M hqn

end CycSym2

#print axioms CycSym2.cmap_psi
#print axioms CycSym2.cmap_nsm
#print axioms CycSym2.cmap_J2
#print axioms CycSym2.pp_J
#print axioms CycSym2.cyc_recip_J
