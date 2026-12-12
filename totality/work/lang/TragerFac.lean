/-
  lang/TragerFac — an irreducible monic factor over K0 = K[y]/(G) (LGL P2d-0, T4, Tr19b). Let K be a field with a
  zero test, without zero divisors, with 1 ≠ 0 and arbitrarily long lists of distinct nonzero elements, and assume
  every separable monic polynomial of degree ≥ 1 over K has an irreducible monic factor of degree ≥ 1 (hfac). If G
  = h ++ [1] is separable and irreducible, then every separable monic g of degree ≥ 1 over K0 has an irreducible
  monic factor of degree ≥ 1:
      ∃ D, D monic of degree ≥ 1,  D irreducible over K0,  D ∣ g.                                  (trager_fac)
  Proof (Trager): a shift g_s = g(x − sθ) has a separable norm N_s (lang/TragerSep); an irreducible monic factor H
  of N_s (hfac) gives d = gcd(g_s, H), irreducible (lang/TragerIrr) and not a unit (lang/NormCoprime), so
  d = c d' with d' monic of degree ≥ 1 irreducible; d'(x + sθ) divides g (lang/ShiftIrr).
    lin_monic1, irr_of_const, trager_fac
  Lean 4 core plus lang/TragerSep, lang/TragerIrr and lang/ShiftIrr; proofs by hand (lib_ring), no axioms.
-/
import lang.TragerSep
import lang.TragerIrr
import lang.ShiftIrr

namespace TragerFac

open DetChain
open LibPoly (Dist)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_val ext_mk)
open PolQuotZ (qRing)
open ResEuclid (FieldT xg xg_dvd xg_unit)
open HenselPoly (derivP)
open MonicD (MonicD firstN len_firstN dsum monic_ext)

/-- x + t is monic of degree 1. -/
theorem lin_monic1 {T : Type} (L : CRing T) (t : T) : MonicD L [t, L.one] 1 :=
  ⟨rfl, fun i hi => match i, hi with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | 1, h => absurd h (Nat.lt_irrefl _)
    | _ + 2, _ => rfl⟩

/-- **c d′ irreducible ⇒ d′ irreducible.** -/
theorem irr_of_const {T : Type} (L : CRing T) (Z : ZTest L) (c : T) (d dm : PolT L Z)
    (hd : d = (polRing L Z).mul (mk L Z [c]) dm) (hI : LibIrrDomain.Irr (polRing L Z) d) :
    LibIrrDomain.Irr (polRing L Z) dm := fun a b hab => by
  have e : d = (polRing L Z).mul ((polRing L Z).mul (mk L Z [c]) a) b := by
    rw [hd, hab]
    lib_ring
  cases hI _ _ e with
  | inl ha =>
    obtain ⟨w, hw⟩ := ha
    refine Or.inl ⟨(polRing L Z).mul (mk L Z [c]) w, ?_⟩
    rw [← hw]
    lib_ring
  | inr hb => exact Or.inr hb

/-- **an irreducible monic factor over K0 (Trager).** -/
theorem trager_fac {S : Type} (K : CRing S) (F : FieldT K) (hK : NoZD K) (h10 : K.one = K.zero → False)
    (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (hI : ResField.Irr K F (h0 :: hs))
    (hlist : ∀ M : Nat, Exists fun l : List S => Dist l ∧ M < l.length ∧ ∀ x, x ∈ l → F.Z.isZ x = false)
    (hfac : ∀ (l : List S) (e : Nat), MonicD K l (e + 1) → ∀ A u : List S,
      Ext K (addR K (mulR K A l) (mulR K u (derivP K l))) [K.one] →
      Exists fun H : PolT K F.Z => Exists fun e' : Nat =>
        MonicD K H.1 (e' + 1) ∧ LibIrrDomain.Irr (polRing K F.Z) H ∧ LibIrrDomain.Dvd' (polRing K F.Z) H (mk K F.Z l))
    (g : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (d : Nat) (hg : MonicD (qRing K F.Z (h0 :: hs)) g.1 (d + 1))
    (Ag ug : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)))
    (hsep : (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).add ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul Ag (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) g.1))
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul ug (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) (derivP (qRing K F.Z (h0 :: hs)) g.1))) = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one) :
    Exists fun D : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) => Exists fun e'' : Nat =>
      MonicD (qRing K F.Z (h0 :: hs)) D.1 (e'' + 1) ∧ LibIrrDomain.Irr (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) D ∧ LibIrrDomain.Dvd' (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) D g := by
  obtain ⟨s, hN, A, u, hAu⟩ := TragerSep.trager_sep K F hK h10 h0 hs aG cG hB g d hg Ag ug hsep hlist
  have hlen := len_firstN K (dsum (d + 1) (h0 :: hs).length) (TragerAbs.Nsh K F (h0 :: hs) g s).1
  generalize firstN K (TragerAbs.Nsh K F (h0 :: hs) g s).1 (dsum (d + 1) (h0 :: hs).length) = fl at hN hAu hlen
  -- the norm as a list: monic and separable
  have hsepL := ShiftPoly.bez_ext K F.Z (fl ++ [K.one]) A u hAu
  have ed : dsum (d + 1) (h0 :: hs).length = d + dsum (d + 1) hs.length + 1 :=
    Nat.succ_add d (dsum (d + 1) hs.length)
  have hmon : MonicD K (fl ++ [K.one]) (d + dsum (d + 1) hs.length + 1) := by
    rw [← ed, ← hlen]
    exact ⟨NormCoprime.coef_app_len K K.one fl, NormCoprime.coef_app_gt K K.one fl⟩
  obtain ⟨H, e', hH, hirr, hdvd⟩ := hfac (fl ++ [K.one]) _ hmon A.1 u.1 hsepL
  have hpl : Ext K (TragerAbs.Nsh K F (h0 :: hs) g s).1 (fl ++ [K.one]) := fun i =>
    (congrArg (fun P : PolT K F.Z => coef K P.1 i) hN).trans (ext_mk K F.Z (fl ++ [K.one]) i)
  -- the Trager gcd is irreducible
  have hirrD := TragerIrr.trager_irr K F h10 h0 hs aG cG hB hI (TragerAbs.gsh K F (h0 :: hs) g s) (fl ++ [K.one]) A.1 u.1 hpl hsepL
    H e' hH hirr ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (Nat.le_refl _)
  have hdv := xg_dvd (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (TragerAbs.gsh K F (h0 :: hs) g s).1 ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1 (Nat.le_refl _)
  have hun : ∀ w : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)), (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (TragerAbs.gsh K F (h0 :: hs) g s).1 ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.2 w = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one → False := fun w hw => by
    have hu : (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).add ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (TragerAbs.gsh K F (h0 :: hs) g s).1 ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).1 w) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) (TragerAbs.gsh K F (h0 :: hs) g s).1))
        ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (TragerAbs.gsh K F (h0 :: hs) g s).1 ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.1 w) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1)) = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).one :=
      xg_unit (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (TragerAbs.gsh K F (h0 :: hs) g s).1 ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1 w hw
    rw [mk_val, mk_val] at hu
    obtain ⟨E1, hE1⟩ := hdvd
    exact NormCoprime.no_bezout_H K F h10 h0 hs aG cG hB (TragerAbs.gsh K F (h0 :: hs) g s) H E1 e' hH (hN.trans hE1) _ _ hu
  generalize (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length (TragerAbs.gsh K F (h0 :: hs) g s).1 ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.2 = dd at hirrD hdv hun
  obtain ⟨u1, v1, huv⟩ := hdv
  have hgs : mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) (TragerAbs.gsh K F (h0 :: hs) g s).1 = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul dd u1 := huv.1
  have hL : mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1 = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul dd v1 := huv.2
  rw [mk_val] at hgs hL
  have hnz : dd = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).zero → False := fun h0' => by
    apply TragerIrr.liftH_ne_zero K F h10 h0 hs H e' hH
    rw [hL, h0']
    lib_ring
  refine (TragerIrr.unit_or_monic (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) dd hnz).elim (fun hu0 => ?_) (fun hm => ?_)
  · obtain ⟨w, hw⟩ := hu0
    exact (hun w hw).elim
  · obtain ⟨c, dm, edm, hdeq, hdm⟩ := hm
    have hd' : dd = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [c]) dm := hdeq
    have hC : ShiftIrr.Cm (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [(qRing K F.Z (h0 :: hs)).neg ((qRing K F.Z (h0 :: hs)).mul ((AdjRootZ.iota K F.Z (h0 :: hs)).f s) (AdjRootZ.theta K F.Z (h0 :: hs))), (qRing K F.Z (h0 :: hs)).one] g
        = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul dm ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [c]) u1) := by
      show (TragerAbs.gsh K F (h0 :: hs) g s) = _
      rw [hgs, hd']
      lib_ring
    refine ⟨ShiftIrr.Cm (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [((qRing K F.Z (h0 :: hs)).mul ((AdjRootZ.iota K F.Z (h0 :: hs)).f s) (AdjRootZ.theta K F.Z (h0 :: hs))), (qRing K F.Z (h0 :: hs)).one] dm, edm, ?_, ?_, ?_⟩
    · exact monic_ext (qRing K F.Z (h0 :: hs)) _ _ _ (ext_symm (qRing K F.Z (h0 :: hs)) _ _ (ext_mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) _))
        (CompMonic.comp_monic (qRing K F.Z (h0 :: hs)) [((qRing K F.Z (h0 :: hs)).mul ((AdjRootZ.iota K F.Z (h0 :: hs)).f s) (AdjRootZ.theta K F.Z (h0 :: hs))), (qRing K F.Z (h0 :: hs)).one] (lin_monic1 (qRing K F.Z (h0 :: hs)) ((qRing K F.Z (h0 :: hs)).mul ((AdjRootZ.iota K F.Z (h0 :: hs)).f s) (AdjRootZ.theta K F.Z (h0 :: hs)))) (edm + 1) dm.1 hdm)
    · exact ShiftIrr.irr_shift (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) ((qRing K F.Z (h0 :: hs)).mul ((AdjRootZ.iota K F.Z (h0 :: hs)).f s) (AdjRootZ.theta K F.Z (h0 :: hs))) dm (irr_of_const (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) c dd dm hd' hirrD)
    · exact ⟨_, ShiftIrr.dvd_shift (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) ((qRing K F.Z (h0 :: hs)).mul ((AdjRootZ.iota K F.Z (h0 :: hs)).f s) (AdjRootZ.theta K F.Z (h0 :: hs))) g dm _ hC⟩

end TragerFac

#print axioms TragerFac.lin_monic1
#print axioms TragerFac.irr_of_const
#print axioms TragerFac.trager_fac
