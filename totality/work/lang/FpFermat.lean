/-
  lang/FpFermat — Fermat in 𝔽_ℓ[y]/(h̄): x^(ℓ^d) = x for every element (LGL P2d-0, T4, Tr23d-2b).
  Every element of 𝔽_ℓ[y]/(h̄) is a polynomial over ℤ/ℓ in θ (its reduced representative evaluated at θ:
  AdjRootZ.ev_class), the Frobenius iterates commute with such evaluations (UnramGal.fi_ev), and θ^(ℓ^d) = θ
  (FrobPeriod.fi_period), so
      x^(ℓ^d) = x   for all x ∈ 𝔽_ℓ[y]/(h0 :: hs ++ [1]),  d = |hs| + 1.                               (fermat)
    ev_rep, fermat
  Lean 4 core plus lang/FrobPeriod; proofs by hand, no axioms.
-/
import lang.FrobPeriod

namespace FpFermat

open DetChain
open LibPoly (ev)
open Found.Mot60 (mk polRing mk_val)
open AdjRootZ (iota theta)
open PolQuotZ (qRing)
open FrobHom (fi)

/-- every element is its reduced representative evaluated at θ. -/
theorem ev_rep {R : Type} (K : CRing R) (Z : Found.Mot60.ZTest K) (h : List R) (x : PolQuotZ.QT K Z h) :
    ev (qRing K Z h) (x.1.1.map (iota K Z h).f) (theta K Z h) = x := by
  rw [AdjRootZ.ev_class, mk_val]
  exact Subtype.ext x.2

/-- **Fermat**: x^(ℓ^d) = x in 𝔽_ℓ[y]/(h̄). -/
theorem fermat (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1)) (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))) (x : PolQuotZ.QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) :
    fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) x = x := by
  rw [← ev_rep (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) x, UnramGal.fi_ev j (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) hpr (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)), FrobPeriod.fi_period j hpr h0 hs hirr]

end FpFermat

#print axioms FpFermat.ev_rep
#print axioms FpFermat.fermat
