/-
  lang/GcdNormH — the gcd of g and a factor of its norm is not constant (LGL P2d-0, T4, Tr19). Let K be a field
  with a zero test and 1 ≠ 0, G = h ++ [1] separable and irreducible, so that K0 = K[y]/(G) is a field
  (lang/QuotField). For g ∈ K0[x] and H ∈ K[x] monic of degree ≥ 1 dividing N(g), the extended Euclidean gcd d of
  g and H over K0 (lang/ResEuclid.xg, any number of steps) is not a nonzero constant:
      d = c,  c ≠ 0   ⇒   False.                                                                 (gcd_H_nonconst)
  This is the common factor g_i = gcd(g_s, H_i) of the Trager factorisation.
    gcd_H_nonconst
  Lean 4 core plus lang/QuotField and lang/NormCoprime; proofs by hand (lib_ring), no axioms.
-/
import lang.QuotField
import lang.NormCoprime

namespace GcdNormH

open DetChain
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (PolT mk polRing mk_val)
open PolQuotZ (qRing)
open ResEuclid (FieldT xg xg_bezout xg_unit const_unit)
open HenselPoly (derivP)
open MonicD (MonicD)

/-- **gcd(g, H) over K0 is not a nonzero constant.** -/
theorem gcd_H_nonconst {S : Type} (K : CRing S) (F : FieldT K) (h10 : K.one = K.zero → False)
    (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (hI : ResField.Irr K F (h0 :: hs))
    (g : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (H E : PolT K F.Z) (e : Nat)
    (hH : MonicD K H.1 (e + 1))
    (hN : NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) g
      = (polRing K F.Z).mul H E)
    (n : Nat) (c : PolQuotZ.QT K F.Z (h0 :: hs))
    (hd : (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
      ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.2
        = mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [c])
    (hc : (QuotZT.qTestZ K F.Z (h0 :: hs)).isZ c = false) : False := by
  have hu : (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).add
      ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
          (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
            ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).1
          (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [(QuotField.quotField K F (h0 :: hs) hI).inv c]))
        (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) g.1))
      ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
          (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
            ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.1
          (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [(QuotField.quotField K F (h0 :: hs) hI).inv c]))
        (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))
          ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1))
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one :=
    xg_unit (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
      ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1
      (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [(QuotField.quotField K F (h0 :: hs) hI).inv c])
      (by
        rw [hd]
        exact const_unit (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) c hc)
  rw [mk_val, mk_val] at hu
  exact NormCoprime.no_bezout_H K F h10 h0 hs aG cG hB g H E e hH hN _ _ hu

end GcdNormH

#print axioms GcdNormH.gcd_H_nonconst
