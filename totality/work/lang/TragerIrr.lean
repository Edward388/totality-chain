/-
  lang/TragerIrr — the Trager gcd is irreducible (LGL P2d-0, T4, Tr19). Let K be a field with a zero test and
  1 ≠ 0, G = h ++ [1] separable and irreducible (K0 = K[y]/(G) is a field, lang/QuotField), g ∈ K0[x] with a
  separable norm N(g) (lang/NormAbs on lang/PolCoord; separability of any list coefficientwise equal to N(g)), and H ∈ K[x] monic of degree ≥ 1 and irreducible
  (lib/IrrDomain). Then the extended Euclidean gcd d of g and H over K0 is irreducible:
      d = a b  ⇒  a or b is a unit.                                                               (trager_irr)
  Proof: otherwise a = c_a a', b = c_b b' with a', b' monic of degree ≥ 1 (lang/MonicNorm); N(a') and N(b') are
  monic of degree ≥ 1 (lang/NormMonic) and divide N(H) = H^m (d ∣ H), so H divides both (lang/IrrPow); then
  H² ∣ N(d) ∣ N(g), and a root of H in its splitting ring contradicts the separability of N(g)
  (lang/SqFreeRoot).
    unit_or_monic, liftH_ne_zero, h_root, h_dvd_norm, trager_irr
  Lean 4 core plus lang/MonicNorm, lang/NormMonic, lang/SqFreeRoot and lang/QuotField; proofs by hand (lib_ring),
  no axioms.
-/
import lang.MonicNorm
import lang.NormMonic
import lang.SqFreeRoot
import lang.QuotField

namespace TragerIrr

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR mulR mul_congr_l)
open Found.Mot60 (ZTest PolT mk polRing ext_mk mk_val)
open PolQuotZ (qRing)
open ResEuclid (FieldT topNZ topNZ_none mk_nil_ext xg xg_dvd)
open HenselPoly (derivP)
open MonicD (MonicD dsum monic_ext monic_split firstN)
open NormScalar (powK)
open QuotEval (sigH)
open SplitRing (SR)

/-- **a nonzero polynomial over a field is a unit or a constant times a monic of degree ≥ 1.** -/
theorem unit_or_monic {T : Type} (L : CRing T) (FL : FieldT L) (a : PolT L FL.Z)
    (hnz : a = (polRing L FL.Z).zero → False) :
    LibIrrDomain.Unit' (polRing L FL.Z) a ∨
      Exists fun c : T => Exists fun am : PolT L FL.Z => Exists fun e1 : Nat =>
        a = (polRing L FL.Z).mul (mk L FL.Z [c]) am ∧ MonicD L am.1 (e1 + 1) := by
  cases ht : topNZ L FL a.1 with
  | none =>
    exact (hnz ((mk_val L FL.Z a).symm.trans (mk_nil_ext L FL a.1 (topNZ_none L FL a.1 ht)))).elim
  | some bc =>
    cases hl : bc.1.length with
    | zero => exact Or.inl (MonicNorm.deg0_unit L FL a bc ht hl)
    | succ e1 =>
      refine Or.inr ⟨bc.2, mk L FL.Z (Found.Mot58.scal L (FL.inv bc.2) a.1), e1, MonicNorm.norm_eq L FL a bc ht, ?_⟩
      have hm := MonicNorm.monic_norm L FL a.1 bc ht
      rw [hl] at hm
      exact monic_ext L _ _ _ (ext_symm L _ _ (ext_mk L FL.Z _)) hm

section
variable {S : Type} (K : CRing S) (F : FieldT K)

/-- **the lift of a monic H of degree ≥ 1 to K0[x] is not 0.** -/
theorem liftH_ne_zero (h10 : K.one = K.zero → False) (h0 : S) (hs : List S) (H : PolT K F.Z) (e : Nat) (hH : MonicD K H.1 (e + 1))
    (hz : (PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).zero) : False := by
  have hm : MonicD (qRing K F.Z (h0 :: hs))
      ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1 (e + 1) :=
    monic_ext _ _ _ _ (ext_symm _ _ _ (ext_mk _ _ _))
      (CompMonic.map_monic K _ (AdjRootZ.iota K F.Z (h0 :: hs)) H.1 (e + 1) hH)
  have c1 := hm.1
  rw [hz] at c1
  have c0 : coef (qRing K F.Z (h0 :: hs))
      ((polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).zero).1 (e + 1)
      = (qRing K F.Z (h0 :: hs)).zero :=
    ext_mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [] (e + 1)
  have h1 : (qRing K F.Z (h0 :: hs)).one = (qRing K F.Z (h0 :: hs)).zero := c1.symm.trans c0
  have σ := sigH K F.Z (SR (h0 :: hs).length S K F.Z (h0 :: hs)).L (SR (h0 :: hs).length S K F.Z (h0 :: hs)).φ
    (h0 :: hs) (NormSplit.rootsS S K F.Z h0 hs 0) (NormSplit.roots_root S K F.Z h0 hs 0)
  exact NormDown.nd_nontriv K _ _ (NormDown.ndSR (h0 :: hs).length S K F.Z (h0 :: hs) (Nat.le_refl _)) h10
    (σ.one.symm.trans ((congrArg σ.f h1).trans σ.zero))

/-- **H² does not divide a separable p** (H monic of degree ≥ 1). -/
theorem h_root (h10 : K.one = K.zero → False) (H : PolT K F.Z) (e : Nat) (hH : MonicD K H.1 (e + 1))
    (p Ap cp : List S) (hsep : Ext K (addR K (mulR K Ap p) (mulR K cp (derivP K p))) [K.one])
    (Q : List S) (hp : Ext K p (mulR K (mulR K H.1 H.1) Q)) : False := by
  have hH' : Ext K H.1 ((coef K H.1 0 :: firstN K H.1.tail e) ++ [K.one]) := monic_split K (e + 1) H.1 hH
  have hr := (RootScale.ev_ext _ (NormSplit.rootsS S K F.Z (coef K H.1 0) (firstN K H.1.tail e) 0) _ _
    (FactorRoot.map_ext K _
      (SR (coef K H.1 0 :: firstN K H.1.tail e).length S K F.Z (coef K H.1 0 :: firstN K H.1.tail e)).φ
      _ _ hH')).trans (NormSplit.roots_root S K F.Z (coef K H.1 0) (firstN K H.1.tail e) 0)
  exact SqFreeRoot.sq_root_false K _ _
    (NormDown.nd_nontriv K _ _ (NormDown.ndSR (coef K H.1 0 :: firstN K H.1.tail e).length S K F.Z
      (coef K H.1 0 :: firstN K H.1.tail e) (Nat.le_refl _)) h10)
    p Ap cp hsep H.1 Q hp _ hr

/-- **H divides the norm of a monic a' of degree ≥ 1 when that norm divides H^m.** -/
theorem h_dvd_norm (h10 : K.one = K.zero → False) (h0 : S) (hs : List S) (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (H : PolT K F.Z) (hirr : LibIrrDomain.Irr (polRing K F.Z) H)
    (am : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))) (e1 : Nat)
    (ham : MonicD (qRing K F.Z (h0 :: hs)) am.1 (e1 + 1)) (W : PolT K F.Z)
    (hw : powK (polRing K F.Z) H (h0 :: hs).length
      = (polRing K F.Z).mul (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) am) W) :
    LibIrrDomain.Dvd' (polRing K F.Z) H
      (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) am) := by
  have hm := NormMonic.norm_monic K F h10 h0 hs aG cG hB am (e1 + 1) ham
  have ed : dsum (e1 + 1) (h0 :: hs).length = e1 + dsum (e1 + 1) hs.length + 1 := Nat.succ_add e1 (dsum (e1 + 1) hs.length)
  rw [ed] at hm
  exact IrrPow.irr_dvd_of_pow K F h10 H _ W _ _ hirr hm hw
end

/-- **the Trager gcd is irreducible.** -/
theorem trager_irr {S : Type} (K : CRing S) (F : FieldT K) (h10 : K.one = K.zero → False) (h0 : S) (hs : List S)
    (aG cG : List S)
    (hB : Ext K (addR K (mulR K aG ((h0 :: hs) ++ [K.one])) (mulR K cG (derivP K ((h0 :: hs) ++ [K.one]))))
      [K.one])
    (hI : ResField.Irr K F (h0 :: hs))
    (g : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)))
    (pl Ap cp : List S) (hpl : Ext K (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) g).1 pl)
    (hsep : Ext K (addR K (mulR K Ap pl) (mulR K cp (derivP K pl))) [K.one])
    (H : PolT K F.Z) (e : Nat) (hH : MonicD K H.1 (e + 1)) (hirr : LibIrrDomain.Irr (polRing K F.Z) H)
    (n : Nat) (hn : ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1.length ≤ n) :
    LibIrrDomain.Irr (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)))
      (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
        ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.2 := by
  have hdv := xg_dvd (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
    ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1 hn
  generalize (xg (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) n g.1
    ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1).2.2 = d at hdv ⊢
  obtain ⟨u, v, huv⟩ := hdv
  have hg0 : mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) g.1
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul d u := huv.1
  have hL0 : mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))
      ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H).1
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul d v := huv.2
  rw [mk_val] at hg0 hL0
  intro a b hab
  -- a and b are nonzero
  have hnz : ∀ x y : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)),
      d = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul x y →
      x = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).zero → False := fun x y hxy hx => by
    apply liftH_ne_zero K F h10 h0 hs H e hH
    rw [hL0, hxy, hx]
    lib_ring
  have hnz' : ∀ x y : PolT (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)),
      d = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul x y →
      y = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).zero → False := fun x y hxy hy => by
    apply liftH_ne_zero K F h10 h0 hs H e hH
    rw [hL0, hxy, hy]
    lib_ring
  refine (unit_or_monic (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) a (hnz a b hab)).elim
    Or.inl (fun ma => ?_)
  refine (unit_or_monic (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) hI) b (hnz' a b hab)).elim
    Or.inr (fun mb => ?_)
  apply False.elim
  obtain ⟨ca, am, ea, ma⟩ := ma
  obtain ⟨cb, bm, eb, mb⟩ := mb
  have ha : a = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
      (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [ca]) am := ma.1
  have hb : b = (polRing (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs))).mul
      (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [cb]) bm := mb.1
  -- the norm laws
  have eL : NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))
      ((PolCoord.liftH K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))).f H)
      = powK (polRing K F.Z) H (h0 :: hs).length :=
    NormAbs.norm_scalar (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))
      (fun i j hj => PolCoord.coordP_pw K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)) i j hj) H
  have e1 := (congrArg (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))) hL0).trans
    (NormAbs.norm_mul (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) d v)
  have e2 := (congrArg (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))) hab).trans
    (NormAbs.norm_mul (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) a b)
  have e3 := (congrArg (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))) ha).trans
    (NormAbs.norm_mul (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) _ am)
  have e4 := (congrArg (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))) hb).trans
    (NormAbs.norm_mul (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) _ bm)
  have eg := (congrArg (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))) hg0).trans
    (NormAbs.norm_mul (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) d u)
  -- H divides N(a') and N(b')
  have da := h_dvd_norm K F h10 h0 hs aG cG hB H hirr am ea ma.2 ((polRing K F.Z).mul ((polRing K F.Z).mul (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) v) ((polRing K F.Z).mul (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) bm) (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [cb])))) (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [ca]))) (by
    rw [← eL, e1, e2, e3, e4]
    lib_ring)
  have db := h_dvd_norm K F h10 h0 hs aG cG hB H hirr bm eb mb.2 ((polRing K F.Z).mul ((polRing K F.Z).mul (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) v) ((polRing K F.Z).mul (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) am) (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [ca])))) (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [cb]))) (by
    rw [← eL, e1, e2, e3, e4]
    lib_ring)
  obtain ⟨s1, hs1⟩ := da
  obtain ⟨s2, hs2⟩ := db
  -- H² divides N(g)
  have hsq : NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) g
      = (polRing K F.Z).mul ((polRing K F.Z).mul H H)
        ((polRing K F.Z).mul
          ((polRing K F.Z).mul (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) u)
            ((polRing K F.Z).mul s2 (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))
              (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [cb]))))
          ((polRing K F.Z).mul s1 (NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs)))
              (mk (qRing K F.Z (h0 :: hs)) (QuotZT.qTestZ K F.Z (h0 :: hs)) [ca])))) := by
    rw [eg, e2, e3, e4, hs1, hs2]
    lib_ring
  have hQ : Exists fun Q : PolT K F.Z => NormAbs.normA (PolCoord.polCS K F.Z (h0 :: hs) (QuotZT.qTestZ K F.Z (h0 :: hs))) g = (polRing K F.Z).mul ((polRing K F.Z).mul H H) Q :=
    ⟨_, hsq⟩
  obtain ⟨Q, hQ⟩ := hQ
  refine h_root K F h10 H e hH pl Ap cp hsep Q.1 (ext_trans K _ _ _ (ext_symm K _ _ hpl) ?_)
  rw [hQ]
  exact ext_trans K _ _ _ (ext_mk K F.Z (mulR K ((polRing K F.Z).mul H H).1 Q.1))
    (mul_congr_l K Q.1 _ _ (ext_mk K F.Z (mulR K H.1 H.1)))

end TragerIrr

#print axioms TragerIrr.unit_or_monic
#print axioms TragerIrr.liftH_ne_zero
#print axioms TragerIrr.h_root
#print axioms TragerIrr.h_dvd_norm
#print axioms TragerIrr.trager_irr
