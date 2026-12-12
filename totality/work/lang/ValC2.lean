/-
  lang/ValC2 — T49/T54 (step 10): **the unit factors modulo p^N**: for ℓn = p − 1, ℓ = α + κ, κ + μ < ℓ,
    red_jacN      red J(ψ_(an), ψ_(bn)) = Σ_x x^(an) (1 − x)^(bn)   in 𝔽_p
    teich_unit    red J(ψ_(αn), ψ_((κ+μ)n)) ≠ 0                       (exponent sum ≥ ℓ: a unit at P; StickL.stick_ab_ge)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ValA1
import lang.StickL

namespace ValC2

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j M k N' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k)
  (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)

include hk hpr in
theorem red_jacN (a b : Nat) :
    RedP2.red (j + 1) M (J2 (ring M) j (TeichN.psiN (j + 1) M N' a) (TeichN.psiN (j + 1) M N' b)) =
      sumK (ring (j + 1 + 1)) (fun x => (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x a)
        (pw (ring (j + 1 + 1)) ((ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one) b))
        (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) := by
  rw [JprHom.j2_map (ring M) (ring (j + 1 + 1)) (RedP2.red (j + 1) M) j (RedP2.red_add (j + 1) M k hk)
    (RedP2.red_zero (j + 1) M k hk) (RedP2.red_mul (j + 1) M k hk)]
  exact sumK_ext (ring (j + 1 + 1)) _ _ (fun x => by
    show (ring (j + 1 + 1)).mul (RedP2.red (j + 1) M (TeichN.psiN (j + 1) M N' a x))
        (RedP2.red (j + 1) M (TeichN.psiN (j + 1) M N' b ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg x)))) = _
    rw [TeichN.red_psiN (j + 1) M k hk hpr, TeichN.red_psiN (j + 1) M k hk hpr,
      show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg x) =
        (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one by lib_ring]) _

include hk hpr in
/-- **J(ψ_(αn), ψ_((κ+μ)n)) is a unit at P when α + κ = ℓ**. -/
theorem teich_unit (α κ μ n : Nat) (hp : j + 1 + 1 = (α + κ) * n) (h1 : 1 ≤ α) (hβ : κ + μ + 1 ≤ α + κ) (hn : 1 ≤ n) :
    RedP2.red (j + 1) M (J2 (ring M) j (TeichN.psiN (j + 1) M N' (α * n)) (TeichN.psiN (j + 1) M N' ((κ + μ) * n))) ≠
      (ring (j + 1 + 1)).zero := by
  rw [red_jacN j M k N' hk hpr]
  exact StickL.stick_ab_ge (j + 1) hpr α κ μ n hp h1 hβ hn

end ValC2

#print axioms ValC2.red_jacN
#print axioms ValC2.teich_unit
