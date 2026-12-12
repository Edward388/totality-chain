/-
  lang/SplitField — splitting fields over good fields (LGL P2d-0, T4, Tr20b). For a good field K (GoodField.Good) and a
  separable monic f ∈ K[x] of degree n there is a good field L with a ring map φ : K → L over which f splits:
      f^φ = ∏_{r ∈ rs} (x − r)   in L[x].                                                         (split_field)
  Induction on n: the factor oracle gives an irreducible monic D ∣ f; K0 = K[y]/(D) is good (GoodField.good_step);
  θ = y mod D is a root of f (FactorRoot.EV, AdjRootZ.theta_root), so f = (x − θ) q (LinFac.factor_mk) with q monic
  of degree n − 1 (cofactor_monic) and separable (DerProd.sep_factor); split q over K0.
    top_one_gen, monic_nz, cofactor_monic, map_map', prodLin, Splits, lin_map, lift_split, split_step, split_field
  Lean 4 core plus lang/RatGood, lang/LinFac and lang/DerProd; proofs by hand (lib_ring), no axioms.
-/
import lang.RatGood
import lang.LinFac
import lang.DerProd

namespace SplitField

open DetChain
open LibPoly (ev divLin)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR coef_scal mul_congr_l)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_mul mk_scal ext_of_mk)
open ResEuclid (FieldT topNZ)
open MonicD (MonicD)
open PolQuotZ (qRing)
open SplitRing (compH idH)
open DerProd (Sep)
open FactorRoot (map_ext map_mulR coef_mapH)

section Gen
variable {T : Type} (L : CRing T)

/-- **k P = f with P, f monic ⇒ k = 1 and equal degrees.** -/
theorem top_one_gen (h10 : L.one = L.zero → False) (k : T) (P f : List T) (D n : Nat) (hP : MonicD L P D)
    (hf : MonicD L f n) (h : Ext L f (scal L k P)) : k = L.one ∧ D = n := by
  have hn := h n
  rw [hf.1, coef_scal] at hn
  have hD := h D
  rw [coef_scal, hP.1] at hD
  match Nat.lt_or_ge D n with
  | Or.inl hlt =>
    rw [hP.2 n hlt] at hn
    exact (h10 (hn.trans (by lib_ring))).elim
  | Or.inr hge =>
    match Nat.lt_or_ge n D with
    | Or.inl hlt =>
      rw [hf.2 D hlt] at hD
      have hk : k = L.zero := by
        have e2 : k = L.mul k L.one := by lib_ring
        rw [e2]
        exact hD.symm
      rw [hk] at hn
      exact (h10 (hn.trans (by lib_ring))).elim
    | Or.inr hge2 =>
      have e : D = n := Nat.le_antisymm hge2 hge
      refine ⟨?_, e⟩
      rw [e, hf.1] at hD
      rw [hD]
      lib_ring

/-- a monic list is not zero in polRing. -/
theorem monic_nz (h10 : L.one = L.zero → False) (Z : ZTest L) (p : List T) (n : Nat) (hp : MonicD L p n)
    (h : mk L Z p = (polRing L Z).zero) : False := by
  have e := ext_of_mk L Z p ((polRing L Z).zero).1 (h.trans (mk_val L Z (polRing L Z).zero).symm) n
  rw [hp.1] at e
  exact h10 e

/-- **p = (x − θ) Q with p monic of degree n + 1 ⇒ Q may be taken monic of degree n.** -/
theorem cofactor_monic (FL : FieldT L) (h10 : L.one = L.zero → False) (θ : T) (p : List T) (Q : PolT L FL.Z)
    (n : Nat) (hp : MonicD L p (n + 1))
    (h : mk L FL.Z p = (polRing L FL.Z).mul (mk L FL.Z [L.neg θ, L.one]) Q) :
    Exists fun q' : List T => MonicD L q' n ∧
      mk L FL.Z p = (polRing L FL.Z).mul (mk L FL.Z [L.neg θ, L.one]) (mk L FL.Z q') := by
  cases ht : topNZ L FL Q.1 with
  | none =>
    exfalso
    have e := ResEuclid.topNZ_none L FL Q.1 ht
    have hQ : Q = (polRing L FL.Z).zero :=
      (mk_val L FL.Z Q).symm.trans ((mk_eq L FL.Z _ _ e).trans (mk_val L FL.Z (polRing L FL.Z).zero))
    rw [hQ] at h
    exact monic_nz L h10 FL.Z p (n + 1) hp (h.trans (by lib_ring))
  | some bc =>
    have hn := MonicNorm.norm_eq L FL Q bc ht
    have hm := MonicNorm.monic_norm L FL Q.1 bc ht
    have hP := MonicD.mul_monic L (scal L (FL.inv bc.2) Q.1) bc.1.length hm 1 [L.neg θ, L.one]
      (TragerFac.lin_monic1 L (L.neg θ))
    have e3 : mk L FL.Z p = mk L FL.Z (scal L bc.2 (mulR L [L.neg θ, L.one] (scal L (FL.inv bc.2) Q.1))) :=
      (h.trans (congrArg (fun t => (polRing L FL.Z).mul (mk L FL.Z [L.neg θ, L.one]) t) hn)).trans (by
        rw [mk_scal, mk_scal, mk_mul, mk_scal]
        lib_ring)
    obtain ⟨hk, hd⟩ := top_one_gen L h10 _ _ _ _ _ hP hp (ext_of_mk L FL.Z _ _ e3)
    have hd' : bc.1.length = n := Nat.succ.inj ((FTAChain.nadd_comm bc.1.length 1).trans hd)
    refine ⟨scal L (FL.inv bc.2) Q.1, hd' ▸ hm, ?_⟩
    refine (h.trans (congrArg (fun t => (polRing L FL.Z).mul (mk L FL.Z [L.neg θ, L.one]) t) hn)).trans ?_
    rw [hk]
    have e1 : mk L FL.Z [L.one] = (polRing L FL.Z).one := rfl
    rw [e1]
    lib_ring

end Gen

theorem map_map' {A B C : Type} (g : A → B) (h : B → C) : ∀ l : List A, (l.map g).map h = l.map (fun a => h (g a))
  | [] => rfl
  | a :: l => congrArg (List.cons (h (g a))) (map_map' g h l)

/-- ∏ (x − r). -/
def prodLin {T : Type} (L : CRing T) (Z : ZTest L) : List T → PolT L Z
  | [] => (polRing L Z).one
  | r :: rs => (polRing L Z).mul (mk L Z [L.neg r, L.one]) (prodLin L Z rs)

/-- f splits over L through φ. -/
def Splits {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (Z : ZTest L) (f : List S) : Prop :=
  Exists fun rs : List T => mk L Z (f.map φ.f) = prodLin L Z rs

theorem lin_map {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (t : S) :
    [K.neg t, K.one].map φ.f = [L.neg (φ.f t), L.one] := by
  show [φ.f (K.neg t), φ.f K.one] = _
  rw [φ.neg, φ.one]

/-- **carrying a linear factor along a ring map.** -/
theorem lift_split {S S0 T : Type} (K : CRing S) (K0 : CRing S0) (L : CRing T) (ι : RHom K K0) (φ1 : RHom K0 L)
    (Z0 : ZTest K0) (ZL : ZTest L) (f : List S) (θ : S0) (q' : List S0) (rs : List T)
    (hfq : mk K0 Z0 (f.map ι.f) = (polRing K0 Z0).mul (mk K0 Z0 [K0.neg θ, K0.one]) (mk K0 Z0 q'))
    (hrs : mk L ZL (q'.map φ1.f) = prodLin L ZL rs) :
    mk L ZL (f.map (compH φ1 ι).f) = prodLin L ZL (φ1.f θ :: rs) := by
  show _ = (polRing L ZL).mul (mk L ZL [L.neg (φ1.f θ), L.one]) (prodLin L ZL rs)
  rw [← hrs, ← mk_mul]
  apply mk_eq
  have e2 := ext_of_mk K0 Z0 _ _ (hfq.trans (mk_mul K0 Z0 _ _).symm)
  have e3 := map_ext K0 L φ1 _ _ e2
  rw [map_map'] at e3
  refine ext_trans L _ _ _ e3 (ext_trans L _ _ _ (map_mulR K0 L φ1 q' _) (mul_congr_l L _ _ _ (fun i => ?_)))
  rw [lin_map]

/-- **one step: adjoin a root θ of an irreducible factor and divide by x − θ.** -/
theorem split_step {S : Type} (K : CRing S) (F : FieldT K) (hG : GoodField.Good K F) (h0 : S) (hs : List S)
    (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z ((h0 :: hs) ++ [K.one]))) (f : List S) (n : Nat)
    (hf : MonicD K f (n + 1)) (hsep : Sep K f) (W : PolT K F.Z)
    (hW : mk K F.Z f = (polRing K F.Z).mul (mk K F.Z ((h0 :: hs) ++ [K.one])) W) :
    Exists fun q' : List (PolQuotZ.QT K F.Z (h0 :: hs)) => MonicD (qRing K F.Z (h0 :: hs)) q' n ∧
      Sep (qRing K F.Z (h0 :: hs)) q' ∧
      mk (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)).Z
        (f.map (AdjRootZ.iota K F.Z (h0 :: hs)).f)
      = (polRing (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)).Z).mul
        (mk (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)).Z
          [(qRing K F.Z (h0 :: hs)).neg (AdjRootZ.theta K F.Z (h0 :: hs)), (qRing K F.Z (h0 :: hs)).one])
        (mk (qRing K F.Z (h0 :: hs)) (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)).Z q') := by
  have hG0 := GoodField.good_step K F hG h0 hs hirr
  have hroot : ev (qRing K F.Z (h0 :: hs)) (f.map (AdjRootZ.iota K F.Z (h0 :: hs)).f) (AdjRootZ.theta K F.Z (h0 :: hs))
      = (qRing K F.Z (h0 :: hs)).zero := by
    have e1 := congrArg (FactorRoot.EV K (qRing K F.Z (h0 :: hs)) (AdjRootZ.iota K F.Z (h0 :: hs)) F.Z
      (AdjRootZ.theta K F.Z (h0 :: hs))) hW
    rw [FactorRoot.EV_mul, FactorRoot.EV_mk, FactorRoot.EV_mk, AdjRootZ.theta_root] at e1
    exact e1.trans (by lib_ring)
  have hfac := LinFac.factor_mk (qRing K F.Z (h0 :: hs))
    (QuotField.quotField K F (h0 :: hs) (SepIrr.irr_res K F (h0 :: hs) hirr)).Z _ _ hroot
  have hfm : MonicD (qRing K F.Z (h0 :: hs)) (f.map (AdjRootZ.iota K F.Z (h0 :: hs)).f) (n + 1) :=
    ⟨(coef_mapH K _ (AdjRootZ.iota K F.Z (h0 :: hs)) f (n + 1)).trans
        ((congrArg (AdjRootZ.iota K F.Z (h0 :: hs)).f hf.1).trans (AdjRootZ.iota K F.Z (h0 :: hs)).one),
      fun i hi => (coef_mapH K _ (AdjRootZ.iota K F.Z (h0 :: hs)) f i).trans
        ((congrArg (AdjRootZ.iota K F.Z (h0 :: hs)).f (hf.2 i hi)).trans (AdjRootZ.iota K F.Z (h0 :: hs)).zero)⟩
  obtain ⟨q', hq', hfq⟩ := cofactor_monic _ _ hG0.2.1 _ _ _ n hfm hfac
  exact ⟨q', hq', DerProd.sep_factor _ _ _ _ q' (DerProd.sep_map K _ (AdjRootZ.iota K F.Z (h0 :: hs)) f hsep) hfq, hfq⟩

/-- **splitting fields over good fields.** -/
theorem split_field : ∀ (n : Nat) (S : Type) (K : CRing S) (F : FieldT K), GoodField.Good K F →
    ∀ f : List S, MonicD K f n → Sep K f →
    Exists fun T : Type => Exists fun L : CRing T => Exists fun FL : FieldT L => Exists fun φ : RHom K L =>
      GoodField.Good L FL ∧ Splits K L φ FL.Z f
  | 0, S, K, F, hG, f, hf, _ => by
    refine ⟨S, K, F, idH K, hG, [], ?_⟩
    show mk K F.Z (f.map (idH K).f) = mk K F.Z [K.one]
    apply mk_eq
    intro i
    rw [coef_mapH K K (idH K) f i]
    cases i with
    | zero => exact hf.1
    | succ j => exact hf.2 (j + 1) (Nat.succ_pos j)
  | n + 1, S, K, F, hG, f, hf, hs => by
    obtain ⟨A, u, hA⟩ := hs
    obtain ⟨D, e', hD, hirr, hdvd⟩ := hG.2.2.2.2 f n hf A u hA
    have hGD : mk K F.Z ((coef K D.1 0 :: MonicD.firstN K D.1.tail e') ++ [K.one]) = D :=
      (mk_eq K F.Z _ _ (ext_symm K _ _ (MonicD.monic_split K (e' + 1) D.1 hD))).trans (mk_val K F.Z D)
    have hirrG : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z ((coef K D.1 0 :: MonicD.firstN K D.1.tail e') ++ [K.one])) := by
      rw [hGD]
      exact hirr
    obtain ⟨W, hW⟩ := hdvd
    rw [← hGD] at hW
    obtain ⟨q', hq', hsq, hfq⟩ := split_step K F hG _ _ hirrG f n hf ⟨A, u, hA⟩ W hW
    obtain ⟨T, L, FL, φ1, hGL, rs, hrs⟩ :=
      split_field n _ _ _ (GoodField.good_step K F hG _ _ hirrG) q' hq' hsq
    exact ⟨T, L, FL, compH φ1 _, hGL, _ :: rs, lift_split _ _ _ _ φ1 _ _ f _ q' rs hfq hrs⟩

end SplitField

#print axioms SplitField.top_one_gen
#print axioms SplitField.monic_nz
#print axioms SplitField.cofactor_monic
#print axioms SplitField.map_map'
#print axioms SplitField.prodLin
#print axioms SplitField.Splits
#print axioms SplitField.lin_map
#print axioms SplitField.lift_split
#print axioms SplitField.split_step
#print axioms SplitField.split_field
