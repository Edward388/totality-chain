/-
  bsd/CovAA.lean — BSD goal T39F-E1e-3i (the addition cover agrees with window 1's group law at two finite points in
  any representatives): over K = Q[t]/(g), g in normal form with 1 /= 0 and disc E /= 0, for points
  [X1 : Y1 : Z1], [X2 : Y2 : Z2] of E(K) with Z1, Z2 /= 0, every value w of the cover MapsAtO.cov E at them is
  proportional to window 1's sum WeierBridge.wadd of the points ToPG.toP [X : Y : Z] = (X/Z, Y/Z), written as a
  projective triple (bsd/WAffAdd.fromPt). As in bsd/SubAffG: write X_i = Z_i x_i, Y_i = Z_i y_i (bsd/AffPt.aff_pt);
  a value w' at the affine points (bsd/MapsPairP.maps_pairP) is a value at the given representatives
  (bsd/MapsAff.maps_aff, bsd/MapsSlot2.maps_aff2), so w ~ w' (bsd/MapsUniq2); w' ~ fromPt(waddA) (bsd/CovW.cov_w);
  w' is nonzero, so w ~ fromPt(waddA) (bsd/PropTrans.prop_trans); and toP [Z x : Z y : Z] = (x, y).
    isz_f      Z /= 0 gives the zero test false
    toP_aff    toP at Z /= 0
    div_eq     (Z x) / Z = x
    cov_aa     the statement
  Lean 4 core plus bsd/CovW, bsd/ToPG, bsd/SubAffG. Proofs by hand.
-/
import bsd.CovW
import bsd.ToPG
import bsd.SubAffG

namespace CovAA
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  ChordGroup WeierBridge

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- Z /= 0 gives the zero test false. -/
theorem isz_f (F : FD (kRing g n hg hg1)) (Z : Kt g) (hZ : Z.1 ≠ []) : F.isz Z = false := by
  cases h : F.isz Z with
  | false => rfl
  | true => exact (hZ (congrArg Subtype.val (F.hz Z h))).elim

/-- toP at Z /= 0. -/
theorem toP_aff (F : FD (kRing g n hg hg1)) (X Y Z : Kt g) (hZ : Z.1 ≠ []) :
    ToPG.toP (kRing g n hg hg1) F X Y Z = Pt.A (CRing.mul (kRing g n hg hg1) X (F.inv Z)) (CRing.mul (kRing g n hg hg1) Y (F.inv Z)) := by
  unfold ToPG.toP
  rw [isz_f g n hg hg1 F Z hZ]

/-- (Z x) / Z = x. -/
theorem div_eq (F : FD (kRing g n hg hg1)) (Z x : Kt g) (hZ : Z.1 ≠ []) :
    CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z x) (F.inv Z) = x := by
  have hi := F.hi Z (isz_f g n hg hg1 F Z hZ)
  have k : CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z x) (F.inv Z)
      = CRing.add (kRing g n hg hg1) x (CRing.mul (kRing g n hg hg1) x (CRing.add (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) (F.inv Z) Z) (CRing.neg (kRing g n hg hg1) (CRing.one (kRing g n hg hg1))))) := by
    generalize F.inv Z = e
    lib_ring
  rw [k, hi]
  lib_ring

/-- **Cover values at two finite points in any representatives are proportional to window 1's sum.** -/
theorem cov_aa (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X1 Y1 Z1 X2 Y2 Z2 : Kt g)
    (hZ1 : Z1.1 ≠ []) (hZ2 : Z2.1 ≠ []) (hP1 : PtE g E [X1.1, Y1.1, Z1.1]) (hP2 : PtE g E [X2.1, Y2.1, Z2.1])
    (w : List QP) (hwK : ∀ a, a ∈ w → KElt g a)
    (hm : MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w) :
    PropK g w (WAffAdd.fromPt g (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3))
      (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2))) := by
  obtain ⟨x1, y1, hx1, hy1, eX1, eY1, h1⟩ := AffPt.aff_pt g n hg hg1 hnf E X1.1 Y1.1 Z1.1 hP1 hZ1
  obtain ⟨x2, y2, hx2, hy2, eX2, eY2, h2⟩ := AffPt.aff_pt g n hg hg1 hnf E X2.1 Y2.1 Z2.1 hP2 hZ2
  obtain ⟨w', hw', mw'⟩ := MapsPairP.maps_pairP g n hg hg1 hnf hone E hd ⟨x1, hx1⟩ ⟨y1, hy1⟩ ⟨x2, hx2⟩ ⟨y2, hy2⟩ h1 h2
  have m1 := MapsAff.maps_aff g n hg hg1 hnf Z1 ⟨x1, hx1⟩ ⟨y1, hy1⟩ hZ1 [⟨x2, hx2⟩, ⟨y2, hy2⟩, CRing.one (kRing g n hg hg1)]
    (MapsAtO.cov E) (CovDeg.cov_deg E) w' mw'
  have m2 : MapsTo g (MapsAtO.cov E) ([kmul g Z1.1 x1, kmul g Z1.1 y1, Z1.1] ++ [kmul g Z2.1 x2, kmul g Z2.1 y2, Z2.1]) w' :=
    MapsSlot2.maps_aff2 g n hg hg1 hnf Z2 ⟨x2, hx2⟩ ⟨y2, hy2⟩ hZ2
      [CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩, CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩, Z1] rfl (MapsAtO.cov E) (CovDeg.cov_deg E) w' m1
  rw [← eX1, ← eY1, ← eX2, ← eY2] at m2
  have hxs := TrivSub.kelt_app g _ _ hP1.1.2.1 hP2.1.2.1
  have pw : PropK g w w' :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w w' hxs hwK hw'.1.2.1 hm m2
  have cw := CovW.cov_w g n hg hg1 hnf hone E hd ⟨x1, hx1⟩ ⟨y1, hy1⟩ ⟨x2, hx2⟩ ⟨y2, hy2⟩ h1 h2 w' hw'.1.2.1 mw'
  obtain ⟨a, ha, hne⟩ := mw'.1
  obtain ⟨k, hk⟩ := MapsUniq.mem_idx a hne w' ha
  have tr := PropTrans.prop_trans g n hg hg1 hnf w w' _ hwK hw'.1.2.1
    (CovW.from_K g n hg hg1 _) k hk pw cw
  have eXK1 : X1 = CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩ := Subtype.ext eX1
  have eYK1 : Y1 = CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩ := Subtype.ext eY1
  have eXK2 : X2 = CRing.mul (kRing g n hg hg1) Z2 ⟨x2, hx2⟩ := Subtype.ext eX2
  have eYK2 : Y2 = CRing.mul (kRing g n hg hg1) Z2 ⟨y2, hy2⟩ := Subtype.ext eY2
  rw [toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1 hZ1, toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2 hZ2, eXK1, eYK1, eXK2, eYK2]
  have key : wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (Pt.A (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z1)) (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z1))) (Pt.A (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z2 ⟨x2, hx2⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z2)) (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z2 ⟨y2, hy2⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z2)))
      = wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (Pt.A ⟨x1, hx1⟩ ⟨y1, hy1⟩) (Pt.A ⟨x2, hx2⟩ ⟨y2, hy2⟩) := by
    rw [div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z1 ⟨x1, hx1⟩ hZ1, div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z1 ⟨y1, hy1⟩ hZ1,
      div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z2 ⟨x2, hx2⟩ hZ2, div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z2 ⟨y2, hy2⟩ hZ2]
  exact (congrArg (fun P => PropK g w (WAffAdd.fromPt g P)) key).mpr tr

end

end CovAA

#print axioms CovAA.isz_f
#print axioms CovAA.toP_aff
#print axioms CovAA.div_eq
#print axioms CovAA.cov_aa
