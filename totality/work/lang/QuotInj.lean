/-
  lang/QuotInj — an injective coefficient map stays injective on K[x]/(h) (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-1b).
  An element of K[x]/(h) is determined by its coordinates on 1, θ, …, θ^(deg h − 1) (coord_eq, from
  MulMat.expand), and the map ψ : K[x]/(h) → L[x]/(h^φ) induced by φ : K → L acts on coordinates by φ
  (QuotMap.coord_psi). So if φ is injective (e.g. ℤ → ℚ), so is ψ (psi_inj), and an element of ℤ[θ] that vanishes
  in ℚ[θ] is zero (psi_zero): a relation among conjugates proved in the number field ℚ[θ] holds in ℤ[θ], where
  lang/QuotRel lifts it to a multiple of h in ℤ[x].
    ssum_ext, coord_eq, psi_inj, psi_zero
  Lean 4 core plus lang/QuotMap; proofs by hand, no axioms.
-/
import lang.QuotMap

namespace QuotInj

open DetChain DetN
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT)
open PolQuotZ (QT qRing)
open MulMat (coord Ssum expand)
open QuotMap (psi coord_psi quotMapH)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

theorem ssum_ext : ∀ (t : Nat) (f g : Nat → R), (∀ s, f s = g s) → Ssum K Z h t f = Ssum K Z h t g
  | 0, _, _, _ => rfl
  | t + 1, f, g, hfg => by
    show (qRing K Z h).add ((AdjRootZ.iota K Z h).f (f 0))
        ((qRing K Z h).mul (AdjRootZ.theta K Z h) (Ssum K Z h t (shc f)))
      = (qRing K Z h).add ((AdjRootZ.iota K Z h).f (g 0))
        ((qRing K Z h).mul (AdjRootZ.theta K Z h) (Ssum K Z h t (shc g)))
    rw [hfg 0, ssum_ext t (shc f) (shc g) (fun s => hfg (s + 1))]

/-- **an element of K[x]/(h) is determined by its coordinates.** -/
theorem coord_eq (a b : QT K Z h) (hc : ∀ s, coord K Z h s a = coord K Z h s b) : a = b :=
  (expand K Z h a).symm.trans ((ssum_ext K Z h h.length _ _ hc).trans (expand K Z h b))

end

section
variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L) (h : List S)

/-- **ψ is injective when φ is.** -/
theorem psi_inj (hφ : ∀ x y, φ.f x = φ.f y → x = y) (a b : QT K Z h)
    (e : psi K Z L ZL φ h a = psi K Z L ZL φ h b) : a = b :=
  coord_eq K Z h a b (fun s => hφ _ _ ((coord_psi K Z L ZL φ h s a).symm.trans
    ((congrArg (coord L ZL (h.map φ.f) s) e).trans (coord_psi K Z L ZL φ h s b))))

/-- **an element vanishing after ψ is zero.** -/
theorem psi_zero (hφ : ∀ x y, φ.f x = φ.f y → x = y) (a : QT K Z h)
    (e : psi K Z L ZL φ h a = (qRing L ZL (h.map φ.f)).zero) : a = (qRing K Z h).zero :=
  psi_inj K Z L ZL φ h hφ a _ (e.trans (quotMapH K Z L ZL φ h).zero.symm)

end

end QuotInj

#print axioms QuotInj.ssum_ext
#print axioms QuotInj.coord_eq
#print axioms QuotInj.psi_inj
#print axioms QuotInj.psi_zero
