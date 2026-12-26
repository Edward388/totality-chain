/-
  bsd/SubAffG.lean — BSD goal T39F-E1e-10 (the subtraction identity at general affine representatives): for points
  [X1 : Y1 : Z1], [X2 : Y2 : Z2] of E(K) with Z1, Z2 /= 0 and any value w of the cover at them, (w, -P2) goes to P1;
  this is bsd/SubSplit.SubAff. Write X_i = Z_i x_i, Y_i = Z_i y_i (bsd/AffPt.aff_pt). A value w' at the affine
  points (bsd/MapsPairP.maps_pairP) is a value at the given representatives (bsd/MapsAff.maps_aff in the first slot,
  bsd/MapsSlot2.maps_aff2 in the second), so w and w' are proportional (bsd/MapsUniq2). The affine identity
  (bsd/SubAffK.sub_affK) at w' is carried back: the second slot by maps_aff2 with
  negY(Z2 x2, Z2 y2, Z2) = Z2 negY(x2, y2, 1), the first slot from w' to w by bsd/MapsIn1.maps_in1, and the target
  from (x1, y1, 1) to (X1, Y1, Z1) by bsd/MapsProp.maps_of_prop.
    neg_scale    negY(Z x, Z y, Z) = Z negY(x, y, 1)
    sub_aff      the statement SubAff
  Lean 4 core plus bsd/SubAffK, bsd/SubSplit, bsd/AffPt, bsd/MapsAff, bsd/MapsSlot2. Proofs by hand.
-/
import bsd.SubAffK
import bsd.SubSplit
import bsd.AffPt
import bsd.MapsAff
import bsd.MapsSlot2

namespace SubAffG
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr SubChord SubTan SubX3

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem neg_scale (E : WCurve) (Z x y : Kt g) :
    NegPt.negY g n hg hg1 E (CRing.mul KR Z x) (CRing.mul KR Z y) Z
      = CRing.mul KR Z (NegPt.negY g n hg hg1 E x y (CRing.one KR)) := by
  unfold NegPt.negY
  lib_ring

/-- **The subtraction identity at general affine representatives (SubAff).** -/
theorem sub_aff (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) :
    SubSplit.SubAff g n hg hg1 E := by
  intro X1 Y1 Z1 X2 Y2 Z2 w hZ1 hZ2 hP1 hP2 hw hm
  obtain ⟨x1, y1, hx1, hy1, eX1, eY1, h1⟩ := AffPt.aff_pt g n hg hg1 hnf E X1.1 Y1.1 Z1.1 hP1 hZ1
  obtain ⟨x2, y2, hx2, hy2, eX2, eY2, h2⟩ := AffPt.aff_pt g n hg hg1 hnf E X2.1 Y2.1 Z2.1 hP2 hZ2
  obtain ⟨w', hw', mw'⟩ := MapsPairP.maps_pairP g n hg hg1 hnf hone E hd ⟨x1, hx1⟩ ⟨y1, hy1⟩ ⟨x2, hx2⟩ ⟨y2, hy2⟩ h1 h2
  have m1 := MapsAff.maps_aff g n hg hg1 hnf Z1 ⟨x1, hx1⟩ ⟨y1, hy1⟩ hZ1 [⟨x2, hx2⟩, ⟨y2, hy2⟩, CRing.one KR]
    (MapsAtO.cov E) (CovDeg.cov_deg E) w' mw'
  have m2 : MapsTo g (MapsAtO.cov E) ([kmul g Z1.1 x1, kmul g Z1.1 y1, Z1.1] ++ [kmul g Z2.1 x2, kmul g Z2.1 y2, Z2.1]) w' :=
    MapsSlot2.maps_aff2 g n hg hg1 hnf Z2 ⟨x2, hx2⟩ ⟨y2, hy2⟩ hZ2
      [CRing.mul KR Z1 ⟨x1, hx1⟩, CRing.mul KR Z1 ⟨y1, hy1⟩, Z1] rfl (MapsAtO.cov E) (CovDeg.cov_deg E) w' m1
  rw [← eX1, ← eY1, ← eX2, ← eY2] at m2
  have hxs := TrivSub.kelt_app g _ _ hP1.1.2.1 hP2.1.2.1
  have pw : PropK g w w' :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w w' hxs hw.1.2.1 hw'.1.2.1 hm m2
  have sa := SubAffK.sub_affK g n hg hg1 hnf hone E hd ⟨x1, hx1⟩ ⟨y1, hy1⟩ ⟨x2, hx2⟩ ⟨y2, hy2⟩ h1 h2 w' hw' mw'
  have eXK : X2 = CRing.mul KR Z2 ⟨x2, hx2⟩ := Subtype.ext eX2
  have eYK : Y2 = CRing.mul KR Z2 ⟨y2, hy2⟩ := Subtype.ext eY2
  have eN : NegPt.negY g n hg hg1 E X2 Y2 Z2
      = CRing.mul KR Z2 (NegPt.negY g n hg hg1 E ⟨x2, hx2⟩ ⟨y2, hy2⟩ (CRing.one KR)) := by
    rw [eXK, eYK]
    exact neg_scale g n hg hg1 E Z2 ⟨x2, hx2⟩ ⟨y2, hy2⟩
  obtain ⟨W1, W2, W3, ew'⟩ := TrivSub.kt3 g E w' hw'
  subst ew'
  have s2 : MapsTo g (MapsAtO.cov E) ([W1.1, W2.1, W3.1] ++ [kmul g Z2.1 x2,
      kmul g Z2.1 (NegPt.negY g n hg hg1 E ⟨x2, hx2⟩ ⟨y2, hy2⟩ (CRing.one KR)).1, Z2.1]) [x1, y1, kone g] :=
    MapsSlot2.maps_aff2 g n hg hg1 hnf Z2 ⟨x2, hx2⟩ (NegPt.negY g n hg hg1 E ⟨x2, hx2⟩ ⟨y2, hy2⟩ (CRing.one KR)) hZ2
      [W1, W2, W3] rfl (MapsAtO.cov E) (CovDeg.cov_deg E) _ sa
  have eN1 : kmul g Z2.1 (NegPt.negY g n hg hg1 E ⟨x2, hx2⟩ ⟨y2, hy2⟩ (CRing.one KR)).1
      = (NegPt.negY g n hg hg1 E X2 Y2 Z2).1 := (congrArg Subtype.val eN).symm
  rw [← eX2, eN1] at s2
  obtain ⟨V1, V2, V3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  have hn2 := NegPt.neg_proj g n hg hg1 hnf E X2 Y2 Z2 hP2
  have s3 := MapsIn1.maps_in1 g n hg hg1 hnf W1 W2 W3 V1 V2 V3 [X2, NegPt.negY g n hg hg1 E X2 Y2 Z2, Z2] rfl
    hw'.1.2.2 hw.1.2.2 (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ s2
  have c1 : kmul g x1 Z1.1 = X1.1 := by
    rw [eX1]
    exact congrArg Subtype.val (show CRing.mul KR ⟨x1, hx1⟩ Z1 = CRing.mul KR Z1 ⟨x1, hx1⟩ by lib_ring)
  have c2 : kmul g y1 Z1.1 = Y1.1 := by
    rw [eY1]
    exact congrArg Subtype.val (show CRing.mul KR ⟨y1, hy1⟩ Z1 = CRing.mul KR Z1 ⟨y1, hy1⟩ by lib_ring)
  have c3 : kmul g (kone g) Z1.1 = Z1.1 :=
    congrArg Subtype.val (show CRing.mul KR (CRing.one KR) Z1 = Z1 by lib_ring)
  have pr := PropScale.prop_scale_r g n hg hg1 Z1.1 [x1, y1, kone g] [x1, y1, kone g] (PtCases.prop_refl g n hg hg1 _)
  have el : [x1, y1, kone g].map (fun a => kmul g a Z1.1) = [X1.1, Y1.1, Z1.1] := by
    show [kmul g x1 Z1.1, kmul g y1 Z1.1, kmul g (kone g) Z1.1] = _
    rw [c1, c2, c3]
  rw [el] at pr
  exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ _ _
    (TrivUnit.kelt3 g _ _ _ hx1 hy1 (CRing.one KR).2) hP1.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [V1, V2, V3, X2, NegPt.negY g n hg hg1 E X2 Y2 Z2, Z2] tup)
    s3 pr hP1.1.2.2

end

end SubAffG

#print axioms SubAffG.neg_scale
#print axioms SubAffG.sub_aff
