/-
  lang/NumExist — every element of ℚ[θ] has an integral numerator (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-0c). For
  the map ψ : ℤ[θ] = ℤ[x]/(h) → ℚ[θ] = ℚ[x]/(h) induced by ℤ → ℚ (lang/QuotMap):
      ψ(ι(c)) = ι(c)                                                                                (psi_iota)
      ∀ a ∈ ℚ[θ], ∃ k, P ∈ ℤ[θ]:  ψ(P) = ψ(ι(k + 1)) · a                                            (num_exists)
  (a common denominator k + 1 of the coordinates of a, lang/GaussIrr.clear_den). Together with lang/NumRel this
  gives, for a conjugate a of θ in the number field, the relation Q(P; k + 1) = 0 in ℤ[θ].
    psi_iota, num_exists
  Lean 4 core plus lang/QuotMap, lang/GaussIrr, lang/SimpleSplit, lang/LocDich; proofs by hand, no axioms.
-/
import lang.QuotMap
import lang.GaussIrr
import lang.SimpleSplit
import lang.LocDich

namespace NumExist

open DetChain
open LibInt (intR)
open LibRat (Q ratR)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_scal)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota qred_mul)
open QuotMap (psi psi_qred)
open KronCast (castQ)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)

section
variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L) (h : List S)

/-- **ψ commutes with the scalar embeddings.** -/
theorem psi_iota (c : S) : psi K Z L ZL φ h ((iota K Z h).f c) = (iota L ZL (h.map φ.f)).f (φ.f c) :=
  (psi_qred K Z L ZL φ h (mk K Z [c])).trans (congrArg (qred L ZL (h.map φ.f)) (SimpleSplit.pm_mk K Z L ZL φ [c]))

end

/-- **every element of ℚ[θ] is ψ(P)/(k + 1) with P ∈ ℤ[θ].** -/
theorem num_exists (h : List Int) (a : QT ratR ratFT.Z (h.map castH.f)) :
    Exists fun k : Nat => Exists fun P : QT intR intZT h =>
      psi intR intZT ratR ratFT.Z castH h P
        = (qRing ratR ratFT.Z (h.map castH.f)).mul
          (psi intR intZT ratR ratFT.Z castH h ((iota intR intZT h).f (Int.ofNat (k + 1)))) a := by
  obtain ⟨k, G, hG⟩ := GaussIrr.clear_den a.1.1
  refine ⟨k, qred intR intZT h (mk intR intZT G), ?_⟩
  rw [psi_iota, psi_qred, SimpleSplit.pm_mk]
  have e1 : mk ratR ratFT.Z (G.map castH.f) = mk ratR ratFT.Z (Found.Mot58.scal ratR (castQ (Int.ofNat (k + 1))) a.1.1) :=
    mk_eq ratR ratFT.Z _ _ hG
  rw [e1, mk_scal, mk_val]
  have hw : qred ratR ratFT.Z (h.map castH.f) a.1 = a := Subtype.ext a.2
  exact (qred_mul ratR ratFT.Z (h.map castH.f) _ _).trans
    (congrArg ((qRing ratR ratFT.Z (h.map castH.f)).mul (qred ratR ratFT.Z (h.map castH.f) (mk ratR ratFT.Z [castQ (Int.ofNat (k + 1))]))) hw)

end NumExist

#print axioms NumExist.psi_iota
#print axioms NumExist.num_exists
