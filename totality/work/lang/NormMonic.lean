/-
  lang/NormMonic — the Trager norm of a monic polynomial is monic of degree deg G · deg a (LGL P2d-0, T4, Tr19).
  Let K be a field with a zero test and 1 ≠ 0, G = h ++ [1] (h = h0 :: hs) separable (a G + c G' = 1
  coefficientwise), K0 = K[y]/(G). For a ∈ K0[x] monic of degree e,
      N_(K0[x]/K[x])(a) is monic of degree e + … + e (deg G times).                              (norm_monic)
  Proof: in the universal splitting ring of G, φ(N a) = Π_k σ_k(a) (lang/NormPolSplit), a product of monic
  polynomials of degree e (lang/MonicD, lang/CompMonic), and a ring map out of a field into a ring with 1 ≠ 0
  reflects monic of exact degree (lang/NormSepA.monic_refl; 1 ≠ 0 by lang/NormDown.nd_nontriv).
    norm_monic
  Lean 4 core plus lang/TragerAbs and lang/NormDown; proofs by hand, no axioms.
-/
import lang.TragerAbs

namespace NormMonic

open DetChain
open Found.Mot57 (Ext ext_symm)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open PolQuotZ (qRing)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open MonicD (MonicD dsum monic_ext prod_monic)
open NormProd (prodT)
open QuotEval (sigH)
open QuotMap (polMapH)
open SplitRing (SR)

/-- **the norm of a monic polynomial of degree e is monic of degree e · deg G.** -/
theorem norm_monic {S : Type} (K : CRing S) (F : FieldT K) (h10 : K.one = K.zero → False)
    (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (a : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (e : Nat)
    (ha : MonicD (qRing K F.Z (h0 :: hs)) a.1 e) :
    MonicD K (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) a).1
      (dsum e (h0 :: hs).length) := by
  have h10' : (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L.one = (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L.zero → False :=
    NormDown.nd_nontriv K _ _ (NormDown.ndSR (h0 :: hs).length S K F.Z (h0 :: hs) (Nat.le_refl _)) h10
  have enp := NormPolSplit.norm_pol_split K F.Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L
    (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ (h0 :: hs)
    (NormSplit.rootsS S K F.Z h0 hs) (NormSplit.roots_root S K F.Z h0 hs)
    (NormSplit.roots_unit S K F.Z h0 hs aG cG hB) a
  have hp := prod_monic (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z e
    (h0 :: hs).length
    (fun k => (polMapH (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))
      (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z
      (sigH K F.Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ
        (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs k) (NormSplit.roots_root S K F.Z h0 hs k))).f a)
    (fun k _ => monic_ext _ _ _ e (ext_symm _ _ _ (ext_mk _ _ _))
      (CompMonic.map_monic (qRing K F.Z (h0 :: hs)) (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L _ a.1 e ha))
  rw [← enp] at hp
  exact NormSepA.monic_refl K F (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L
    (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ h10' _ _
    (monic_ext _ _ _ _ (ext_mk (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).Z _) hp)

end NormMonic

#print axioms NormMonic.norm_monic
