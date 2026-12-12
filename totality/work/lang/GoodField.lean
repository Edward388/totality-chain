/-
  lang/GoodField — fields in which Trager's method runs, and their simple extensions (LGL P2d-0, T4, Tr19e). A
  field K with a zero test is good if it has no zero divisors, 1 ≠ 0, arbitrarily long lists of distinct nonzero
  elements, characteristic 0 (n̄ ≠ 0 for n ≥ 1, lang/DerivCoef.nat1) and the factor oracle (lang/OracleLift.FacOr).
  For an irreducible monic D of degree ≥ 1 over a good K, written D = (h0 :: hs) ++ [1]:
      D is separable,                                                                              (sep_D)
      K[y]/(D) is again good.                                                                       (good_step)
    Char0, Good, nat1_map, char0_lift, sep_D, good_step
  Lean 4 core plus lang/OracleLift and lang/SepIrr; proofs by hand (lib_ring), no axioms.
-/
import lang.OracleLift
import lang.SepIrr

namespace GoodField

open DetChain
open LibPoly (Dist)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (qRing)
open ResEuclid (FieldT)
open HenselPoly (derivP)
open DerivCoef (nat1)
open OracleLift (FacOr)

/-- characteristic 0: n̄ ≠ 0 for n ≥ 1. -/
def Char0 {S : Type} (K : CRing S) (F : FieldT K) : Prop := ∀ n : Nat, F.Z.isZ (nat1 K (n + 1)) = false

/-- **a good field.** -/
abbrev Good {S : Type} (K : CRing S) (F : FieldT K) : Prop :=
  NoZD K ∧ (K.one = K.zero → False) ∧
  (∀ M : Nat, Exists fun l : List S => Dist l ∧ M < l.length ∧ ∀ x, x ∈ l → F.Z.isZ x = false) ∧
  Char0 K F ∧ FacOr K F

theorem nat1_map {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) : ∀ n : Nat, φ.f (nat1 K n) = nat1 L n
  | 0 => φ.zero
  | n + 1 => by
    show φ.f (K.add (nat1 K n) K.one) = L.add (nat1 L n) L.one
    rw [φ.add, φ.one, nat1_map K L φ n]

/-- **characteristic 0 passes to K0.** -/
theorem char0_lift {S : Type} (K : CRing S) (F : FieldT K) (h10 : K.one = K.zero → False) (h0 : S) (hs : List S)
    (hI : ResField.Irr K F (h0 :: hs)) (hc : Char0 K F) :
    Char0 (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) := fun n => by
  show (QuotZT.qTestZ K F.Z (h0 :: hs)).isZ (nat1 (qRing K F.Z (h0 :: hs)) (n + 1)) = false
  cases hb : (QuotZT.qTestZ K F.Z (h0 :: hs)).isZ (nat1 (qRing K F.Z (h0 :: hs)) (n + 1)) with
  | false => rfl
  | true =>
    have e0 := (QuotZT.qTestZ K F.Z (h0 :: hs)).sound _ hb
    rw [← nat1_map K _ (AdjRootZ.iota K F.Z (h0 :: hs)), ← (AdjRootZ.iota K F.Z (h0 :: hs)).zero] at e0
    have e1 := NormSepA.phi_inj K F _ (AdjRootZ.iota K F.Z (h0 :: hs)) (OracleLift.k0_nontriv K F.Z h10 h0 hs) _ _ e0
    have e2 := hc n
    rw [e1, F.Z.zero] at e2
    exact Bool.noConfusion e2

/-- **an irreducible monic D = (h0 :: hs) ++ [1] over a field of characteristic 0 is separable.** -/
theorem sep_D {S : Type} (K : CRing S) (F : FieldT K) (hc : Char0 K F) (h0 : S) (hs : List S)
    (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z ((h0 :: hs) ++ [K.one]))) :
    Exists fun a : List S => Exists fun c : List S =>
      Ext K (addR K (mulR K a ((h0 :: hs) ++ [K.one])) (mulR K c (derivP K ((h0 :: hs) ++ [K.one])))) [K.one] := by
  refine SepIrr.sep_of_irr K F h0 hs hirr ?_
  rw [DerivCoef.coef_derivP]
  have e : coef K ((h0 :: hs) ++ [K.one]) (hs.length + 1) = K.one :=
    NormCoprime.coef_app_len K K.one (h0 :: hs)
  rw [e]
  have e2 : K.mul (nat1 K (hs.length + 1)) K.one = nat1 K (hs.length + 1) := by lib_ring
  rw [e2]
  exact hc hs.length

/-- **K[y]/(D) is good when K is good and D = (h0 :: hs) ++ [1] is irreducible.** -/
theorem good_step {S : Type} (K : CRing S) (F : FieldT K) (hG : Good K F) (h0 : S) (hs : List S)
    (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z ((h0 :: hs) ++ [K.one]))) :
    Good (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)) := by
  obtain ⟨hK, h10, hlist, hc, hfac⟩ := hG
  obtain ⟨aG, cG, hB⟩ := sep_D K F hc h0 hs hirr
  exact ⟨OracleLift.field_nozd _ (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)), OracleLift.k0_nontriv K F.Z h10 h0 hs,
    OracleLift.k0_list K F h10 h0 hs hlist, char0_lift K F h10 h0 hs _ hc,
    OracleLift.fac_lift K F hK h10 h0 hs aG cG hB _ hlist hfac⟩

end GoodField

#print axioms GoodField.Char0
#print axioms GoodField.Good
#print axioms GoodField.nat1_map
#print axioms GoodField.char0_lift
#print axioms GoodField.sep_D
#print axioms GoodField.good_step
