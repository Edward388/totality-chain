/-
  bsd/RelMapsPf.lean — BSD goal T39F-E1e-3k (the statement RelMaps of bsd/TrivC3): over K = Q[t]/(g), g in normal
  form with 1 /= 0 and disc E /= 0, if P + Q = R in the sense of stmt/bsdf/Sha.AddRelK then the addition cover sends
  (P, Q) to R. A value w of the cover exists (bsd/MapsPt.maps_pt) and w ~ F = fromPt(wadd(toP P, toP Q))
  (bsd/CovP.cov_p). R ~ F as well: when P = O (Z1 = 0) AddRelK gives R ~ Q and Q ~ fromPt(toP Q) (rep_prop); when
  Q = O, R ~ P; when both are finite AddRelK gives AffAddK at the affine coordinates and R ~ fromPt(waddA)
  (bsd/AffUniq.aff_uniq with bsd/WAffAdd.w_aff). F has a nonzero entry (from_idx), so w ~ R and R is a value
  (bsd/MapsProp.maps_of_prop). This is one of the two inputs of clause 3 of the trivial torsor (bsd/TrivC3.clause3);
  the other, AssocCov, is the associativity of wadd (window 1).
    wadd_O_r    wadd P O = P
    from_idx    fromPt has a nonzero entry
    rep_prop    [X : Y : Z] ~ fromPt(toP [X : Y : Z]) for a point of E(K)
    rel_maps    RelMaps
  Lean 4 core plus bsd/CovP, bsd/TrivC3, bsd/MapsPt, bsd/PtZero. Proofs by hand.
-/
import bsd.CovP
import bsd.TrivC3
import bsd.MapsPt
import bsd.PtZero

namespace RelMapsPf
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  ChordGroup WeierBridge

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- wadd P O = P. -/
theorem wadd_O_r (F : FD (kRing g n hg hg1)) (a1 a2 a3 a4 : Kt g) : ∀ P : Pt (Kt g), wadd (kRing g n hg hg1) F a1 a2 a3 a4 P Pt.O = P
  | Pt.O => rfl
  | Pt.A _ _ => rfl

/-- fromPt has a nonzero entry. -/
theorem from_idx (hone : kone g ≠ []) : ∀ P : Pt (Kt g), ∃ k, nthD (WAffAdd.fromPt g P) k [] ≠ []
  | Pt.O => ⟨1, hone⟩
  | Pt.A _ _ => ⟨2, hone⟩

/-- **A point of E(K) is proportional to fromPt of its toP.** -/
theorem rep_prop (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X Y Z : Kt g) (hP : PtE g E [X.1, Y.1, Z.1]) :
    PropK g [X.1, Y.1, Z.1] (WAffAdd.fromPt g (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X Y Z)) := by
  cases AffSplit.zero_cases g n hg hg1 Z with
  | inl e =>
    subst e
    rw [CovP.toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X Y]
    exact PtZero.pt_zero g n hg hg1 hnf E X.1 Y.1 hP
  | inr hZ =>
    obtain ⟨x, y, hx, hy, eX, eY, _⟩ := AffPt.aff_pt g n hg hg1 hnf E X.1 Y.1 Z.1 hP hZ
    rw [CovAA.toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X Y Z hZ]
    have eXK : X = CRing.mul (kRing g n hg hg1) Z ⟨x, hx⟩ := Subtype.ext eX
    have eYK : Y = CRing.mul (kRing g n hg hg1) Z ⟨y, hy⟩ := Subtype.ext eY
    have key : WAffAdd.fromPt g (Pt.A (CRing.mul (kRing g n hg hg1) X ((KFD.kFD g n hg hg1 hnf hone).inv Z)) (CRing.mul (kRing g n hg hg1) Y ((KFD.kFD g n hg hg1 hnf hone).inv Z)))
        = [x, y, kone g] := by
      rw [eXK, eYK, CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z ⟨x, hx⟩ hZ, CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z ⟨y, hy⟩ hZ]
      rfl
    have c1 : kmul g x Z.1 = X.1 := by
      rw [eX]
      exact kmul_comm g n hg hg1 x Z.1
    have c2 : kmul g y Z.1 = Y.1 := by
      rw [eY]
      exact kmul_comm g n hg hg1 y Z.1
    have c3 : kmul g (kone g) Z.1 = Z.1 :=
      (kmul_comm g n hg hg1 (kone g) Z.1).trans (kmul_one g n hg hg1 Z.1 Z.2)
    have pr := PropScale.prop_scale_r g n hg hg1 Z.1 [x, y, kone g] [x, y, kone g] (PtCases.prop_refl g n hg hg1 _)
    have el : [x, y, kone g].map (fun a => kmul g a Z.1) = [X.1, Y.1, Z.1] := by
      show [kmul g x Z.1, kmul g y Z.1, kmul g (kone g) Z.1] = _
      rw [c1, c2, c3]
    rw [el] at pr
    exact (congrArg (fun v => PropK g [X.1, Y.1, Z.1] v) key).mpr (PropScale.prop_symm g n hg hg1 _ _ pr)

include hg hg1 in
/-- **RelMaps: the addition relation agrees with the cover.** -/
theorem rel_maps (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) : TrivC3.RelMaps g E := by
  intro P Q R hP hQ hR hrel
  obtain ⟨X1, Y1, Z1, e1⟩ := TrivSub.kt3 g E P hP
  obtain ⟨X2, Y2, Z2, e2⟩ := TrivSub.kt3 g E Q hQ
  subst e1
  subst e2
  obtain ⟨w, hwP, hw⟩ := MapsPt.maps_pt g n hg hg1 hnf hone E hd X1.1 Y1.1 Z1.1 X2.1 Y2.1 Z2.1 hP hQ
  have cp := CovP.cov_p g n hg hg1 hnf hone E hd X1 Y1 Z1 X2 Y2 Z2 hP hQ w hwP.1.2.1 hw
  have rp : PropK g R (WAffAdd.fromPt g (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3))
      (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2))) := by
    cases AffSplit.zero_cases g n hg hg1 Z1 with
    | inl ez1 =>
      subst ez1
      have hev1 : evalK g (eqE E) [X1.1, Y1.1, []] = [] := hP.2 (eqE E) (List.Mem.head _)
      have eX1 : X1 = (CRing.zero (kRing g n hg hg1)) := Subtype.ext (ZeroZ.z0_x g n hg hg1 hnf E X1 Y1 hev1)
      subst eX1
      rw [CovP.toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) (CRing.zero (kRing g n hg hg1)) Y1]
      have hRQ : PropK g R [X2.1, Y2.1, Z2.1] := hrel.1 rfl
      have rq := rep_prop g n hg hg1 hnf hone E X2 Y2 Z2 hQ
      obtain ⟨a, ha, hne⟩ := hQ.1.2.2
      obtain ⟨k, hk⟩ := MapsUniq.mem_idx a hne _ ha
      exact PropTrans.prop_trans g n hg hg1 hnf R _ _ hR.1.2.1 hQ.1.2.1 (CovW.from_K g n hg hg1 _) k hk hRQ rq
    | inr hZ1 =>
      cases AffSplit.zero_cases g n hg hg1 Z2 with
      | inl ez2 =>
        subst ez2
        have hev2 : evalK g (eqE E) [X2.1, Y2.1, []] = [] := hQ.2 (eqE E) (List.Mem.head _)
        have eX2 : X2 = (CRing.zero (kRing g n hg hg1)) := Subtype.ext (ZeroZ.z0_x g n hg hg1 hnf E X2 Y2 hev2)
        subst eX2
        rw [CovP.toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) (CRing.zero (kRing g n hg hg1)) Y2]
        have key : WAffAdd.fromPt g (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) Pt.O)
            = WAffAdd.fromPt g (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) :=
          congrArg (WAffAdd.fromPt g) (wadd_O_r g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) _ _ _ _ _)
        have hRP : PropK g R [X1.1, Y1.1, Z1.1] := hrel.2.1 rfl
        have rq := rep_prop g n hg hg1 hnf hone E X1 Y1 Z1 hP
        obtain ⟨a, ha, hne⟩ := hP.1.2.2
        obtain ⟨k, hk⟩ := MapsUniq.mem_idx a hne _ ha
        exact (congrArg (fun v => PropK g R v) key).mpr
          (PropTrans.prop_trans g n hg hg1 hnf R _ _ hR.1.2.1 hP.1.2.1 (CovW.from_K g n hg hg1 _) k hk hRP rq)
      | inr hZ2 =>
        obtain ⟨x1, y1, hx1, hy1, eX1, eY1, h1⟩ := AffPt.aff_pt g n hg hg1 hnf E X1.1 Y1.1 Z1.1 hP hZ1
        obtain ⟨x2, y2, hx2, hy2, eX2, eY2, h2⟩ := AffPt.aff_pt g n hg hg1 hnf E X2.1 Y2.1 Z2.1 hQ hZ2
        have hA : AffAddK g E x1 y1 x2 y2 R :=
          hrel.2.2 hZ1 hZ2 x1 y1 x2 y2 (eX1.trans (kmul_comm g n hg hg1 Z1.1 x1))
            (eY1.trans (kmul_comm g n hg hg1 Z1.1 y1)) (eX2.trans (kmul_comm g n hg hg1 Z2.1 x2))
            (eY2.trans (kmul_comm g n hg hg1 Z2.1 y2))
        have au := AffUniq.aff_uniq g n hg hg1 hnf hone E ⟨x1, hx1⟩ ⟨y1, hy1⟩ ⟨x2, hx2⟩ ⟨y2, hy2⟩ h1 h2 R _ hR.1.2.1
          (CovW.from_K g n hg hg1 _) hA (WAffAdd.w_aff g n hg hg1 hnf hone E ⟨x1, hx1⟩ ⟨y1, hy1⟩ ⟨x2, hx2⟩ ⟨y2, hy2⟩ h1 h2)
        have eXK1 : X1 = CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩ := Subtype.ext eX1
        have eYK1 : Y1 = CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩ := Subtype.ext eY1
        have eXK2 : X2 = CRing.mul (kRing g n hg hg1) Z2 ⟨x2, hx2⟩ := Subtype.ext eX2
        have eYK2 : Y2 = CRing.mul (kRing g n hg hg1) Z2 ⟨y2, hy2⟩ := Subtype.ext eY2
        rw [CovAA.toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1 hZ1, CovAA.toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2 hZ2, eXK1, eYK1, eXK2, eYK2]
        have key : wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (Pt.A (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z1)) (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z1))) (Pt.A (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z2 ⟨x2, hx2⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z2)) (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z2 ⟨y2, hy2⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z2)))
            = wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (Pt.A ⟨x1, hx1⟩ ⟨y1, hy1⟩) (Pt.A ⟨x2, hx2⟩ ⟨y2, hy2⟩) := by
          rw [CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z1 ⟨x1, hx1⟩ hZ1, CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z1 ⟨y1, hy1⟩ hZ1,
            CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z2 ⟨x2, hx2⟩ hZ2, CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z2 ⟨y2, hy2⟩ hZ2]
        exact (congrArg (fun P => PropK g R (WAffAdd.fromPt g P)) key).mpr au
  obtain ⟨k, hk⟩ := from_idx g hone (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3))
      (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2))
  have pw : PropK g w R := PropTrans.prop_trans g n hg hg1 hnf w _ R hwP.1.2.1 (CovW.from_K g n hg hg1 _) hR.1.2.1
    k hk cp (PropScale.prop_symm g n hg hg1 _ _ rp)
  exact MapsProp.maps_of_prop g n hg hg1 hnf (MapsAtO.cov E) _ w R hwP.1.2.1 hR.1.2.1
    (fun tup _ => ValK.valAt_K g n hg hg1 _ (TrivSub.kelt_app g _ _ hP.1.2.1 hQ.1.2.1) tup) hw pw hR.1.2.2

end

end RelMapsPf

#print axioms RelMapsPf.wadd_O_r
#print axioms RelMapsPf.from_idx
#print axioms RelMapsPf.rep_prop
#print axioms RelMapsPf.rel_maps
