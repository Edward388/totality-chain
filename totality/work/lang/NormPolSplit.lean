/-
  lang/NormPolSplit — the Trager norm of a polynomial as a product of conjugate polynomials (LGL P2d-0, T4).
  Let K have a zero test, G = h ++ [1], K0 = K[y]/(G), φ : K → B a ring map into a ring B with a zero test and
  b_0, …, b_(m−1) roots of φ(G) with Vandermonde determinant a unit (m = deg G). With σ_k : K0 → B, y ↦ b_k
  (lang/QuotEval) acting on coefficients, for every g ∈ K0[x]
      φ(N_(K0[x]/K[x]) g) = Π_(k<m) σ_k(g)   in B[x]                                           (norm_pol_split)
  (lang/NormProdA on lang/PolCoord.polCS; the constants c ↦ c of B → B[x] form a ring map, constH).
    constH, hat_iota, hat_theta, vand_const, norm_pol_split
  Lean 4 core plus lang/NormProdA, lang/PolCoord, lang/QuotMap, lang/NormSplit; proofs by hand, no axioms.
-/
import lang.NormProdA
import lang.PolCoord
import lang.QuotMap
import lang.NormSplit

namespace NormPolSplit

open DetChain DetN
open LibPoly (ev)
open Found.Mot55 (RHom mapC det_map)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans trim_nil)
open Found.Mot58 (addR negR mulR add_congr neg_congr mul_congr_l mul_congr_r cons_congr)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk)
open FactorRoot (coef_mapH map_ext)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open MulMat (colsF)
open NormDvd (pw)
open NormScalar (peq_cols2)
open SplitUnit (Unit)
open QuotEval (sigH sig_iota sig_theta)
open QuotMap (polMapH)
open NormProd (prodT)

/-- **the constants** B → B[x]. -/
def constH {B : Type} (L : CRing B) (Z : ZTest L) : RHom L (polRing L Z) where
  f c := mk L Z [c]
  add a b := mk_eq L Z _ _ (add_congr L [a] _ [b] _ (ext_symm L _ _ (ext_mk L Z [a])) (ext_symm L _ _ (ext_mk L Z [b])))
  mul a b := mk_eq L Z _ _ (ext_trans L _ _ _ (fun i => by
      cases i with
      | zero =>
        show L.mul a b = L.add (L.mul a b) L.zero
        rw [L.add_comm, L.zero_add]
      | succ _ => rfl)
    (ext_trans L _ _ _ (mul_congr_l L [b] [a] _ (ext_symm L _ _ (ext_mk L Z [a])))
      (mul_congr_r L [b] _ (ext_symm L _ _ (ext_mk L Z [b])) _)))
  neg a := mk_eq L Z _ _ (neg_congr L [a] _ (ext_symm L _ _ (ext_mk L Z [a])))
  zero := Subtype.ext (trim_nil L Z.isZ Z.zero [L.zero] (fun i => by
      cases i with
      | zero => rfl
      | succ _ => rfl))
  one := rfl

variable {S B : Type} (K : CRing S) (Z : ZTest K) (L : CRing B) (ZB : ZTest L) (φ : RHom K L) (h : List S)
  (b : Nat → B) (hb : ∀ k, ev L ((h ++ [K.one]).map φ.f) (b k) = L.zero)

/-- σ̂_k ∘ lift = φ̂ on K[x]. -/
theorem hat_iota (k : Nat) (s : PolT K Z) :
    (polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k))).f
      ((PolCoord.liftH K Z h (QuotZT.qTestZ K Z h)).f s) = (polMapH K Z L ZB φ).f s := by
  show mk L ZB ((mk (qRing K Z h) (QuotZT.qTestZ K Z h) (s.1.map (iota K Z h).f)).1.map
      (sigH K Z L φ h (b k) (hb k)).f) = mk L ZB (s.1.map φ.f)
  exact mk_eq L ZB _ _ (ext_trans L _ _ _
    (map_ext (qRing K Z h) L (sigH K Z L φ h (b k) (hb k)) _ _ (ext_mk (qRing K Z h) (QuotZT.qTestZ K Z h) _))
    (fun i => by
      rw [coef_mapH (qRing K Z h) L (sigH K Z L φ h (b k) (hb k)), coef_mapH K (qRing K Z h) (iota K Z h),
        coef_mapH K L φ]
      exact sig_iota K Z L φ h (b k) (hb k) (coef K s.1 i)))

/-- σ̂_k(θ) = b_k as a constant. -/
theorem hat_theta (k : Nat) :
    (polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k))).f
      (PolCoord.thetaP K Z h (QuotZT.qTestZ K Z h)) = (constH L ZB).f (b k) := by
  show mk L ZB ((mk (qRing K Z h) (QuotZT.qTestZ K Z h) [theta K Z h]).1.map (sigH K Z L φ h (b k) (hb k)).f)
    = mk L ZB [b k]
  exact mk_eq L ZB _ _ (ext_trans L _ _ _
    (map_ext (qRing K Z h) L (sigH K Z L φ h (b k) (hb k)) _ _ (ext_mk (qRing K Z h) (QuotZT.qTestZ K Z h) _))
    (cons_congr L _ _ _ _ (sig_theta K Z L φ h (b k) (hb k)) (ext_refl L _)))

/-- the Vandermonde determinant of the constant roots is the constant of the Vandermonde determinant. -/
theorem vand_const :
    det (polRing L ZB) h.length (colsF (fun k j => pw (polRing L ZB)
      ((polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k))).f
        (PolCoord.thetaP K Z h (QuotZT.qTestZ K Z h))) j) h.length)
      = (constH L ZB).f (det L h.length (colsF (fun k j => pw L (b k) j) h.length)) := by
  rw [det_map L (polRing L ZB) (constH L ZB) h.length, NormMap.map_colsF L (polRing L ZB) (constH L ZB)]
  exact det_congr (polRing L ZB) h.length _ _ (peq_cols2 h.length h.length _ _ (fun k j _ _ => by
    show pw (polRing L ZB) ((polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k))).f
        (PolCoord.thetaP K Z h (QuotZT.qTestZ K Z h))) j = (constH L ZB).f (pw L (b k) j)
    rw [hat_theta K Z L ZB φ h b hb k, NormMap.pw_map L (polRing L ZB) (constH L ZB)]))

/-- **φ(N g) = Π σ_k(g) in B[x].** -/
theorem norm_pol_split (hV : Unit L (det L h.length (colsF (fun k j => pw L (b k) j) h.length)))
    (g : PolT (qRing K Z h) (QuotZT.qTestZ K Z h)) :
    (polMapH K Z L ZB φ).f (NormAbs.normA (PolCoord.polCS K Z h (QuotZT.qTestZ K Z h)) g)
      = prodT (polRing L ZB) h.length
          (fun k => (polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k))).f g) := by
  have e := NormProdA.norm_prodA (PolCoord.polCS K Z h (QuotZT.qTestZ K Z h)) (polRing L ZB) (polMapH K Z L ZB φ)
    (fun k => polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k)))
    (fun k s => hat_iota K Z L ZB φ h b hb k s) g
  have hu : Unit (polRing L ZB) (det (polRing L ZB) h.length (colsF (fun k j => pw (polRing L ZB)
      ((polMapH (qRing K Z h) (QuotZT.qTestZ K Z h) L ZB (sigH K Z L φ h (b k) (hb k))).f
        (PolCoord.thetaP K Z h (QuotZT.qTestZ K Z h))) j) h.length)) := by
    rw [vand_const K Z L ZB φ h b hb]
    cases hV with
    | intro w hw => exact ⟨(constH L ZB).f w, by rw [← (constH L ZB).mul, hw, (constH L ZB).one]⟩
  exact NormSplit.cancel_unit (polRing L ZB) _ _ _ hu e

end NormPolSplit

#print axioms NormPolSplit.constH
#print axioms NormPolSplit.hat_iota
#print axioms NormPolSplit.hat_theta
#print axioms NormPolSplit.vand_const
#print axioms NormPolSplit.norm_pol_split
