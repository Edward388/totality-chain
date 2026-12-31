/-
  bsd/CovP.lean — BSD goal T39F-E1e-3j (the addition cover agrees with window 1's group law on all of E(K) x E(K)):
  over K = Q[t]/(g), g in normal form with 1 /= 0 and disc E /= 0, for any two points [X1 : Y1 : Z1], [X2 : Y2 : Z2]
  of E(K) in any representatives, every value w of the cover MapsAtO.cov E at them is proportional to window 1's sum
  WeierBridge.wadd of the points ToPG.toP [X : Y : Z] (O when Z = 0, (X/Z, Y/Z) otherwise), written as a projective
  triple (bsd/WAffAdd.fromPt). Both finite: bsd/CovAA.cov_aa. A point with Z = 0 has X = 0, Y /= 0
  (bsd/ZeroZ.z0_x, bsd/MapsAny.y_nz) and is O; the canonical values at (O, O), (O, (x, y)), ((x, y), O) are
  [0 : 1 : 0], [x : y : 1], [x : y : 1] (bsd/MapsAtO, bsd/MapsAtO2), carried to the given representatives by the slot
  transports (bsd/MapsO.maps_O, bsd/MapsAff.maps_aff, bsd/MapsSlot2), and equal to fromPt of wadd since O is the
  identity of wadd.
    toP_O      toP at Z = 0 is O
    cov_p      the statement
  Lean 4 core plus bsd/CovAA, bsd/MapsAtO2, bsd/MapsO, bsd/ZeroZ, bsd/MapsAny. Proofs by hand.
-/
import bsd.CovAA
import bsd.MapsAtO2
import bsd.MapsO
import bsd.ZeroZ
import bsd.MapsAny

namespace CovP
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  ChordGroup WeierBridge

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- toP at Z = 0 is O. -/
theorem toP_O (F : FD (kRing g n hg hg1)) (X Y : Kt g) : ToPG.toP (kRing g n hg hg1) F X Y (CRing.zero (kRing g n hg hg1)) = Pt.O := by
  unfold ToPG.toP
  rw [isz_of_zero (kRing g n hg hg1) F _ rfl]

/-- **Every value of the cover at two points of E(K) is proportional to window 1's sum.** -/
theorem cov_p (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X1 Y1 Z1 X2 Y2 Z2 : Kt g)
    (hP1 : PtE g E [X1.1, Y1.1, Z1.1]) (hP2 : PtE g E [X2.1, Y2.1, Z2.1])
    (w : List QP) (hwK : ∀ a, a ∈ w → KElt g a)
    (hm : MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w) :
    PropK g w (WAffAdd.fromPt g (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3))
      (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2))) := by
  have hxs := TrivSub.kelt_app g _ _ hP1.1.2.1 hP2.1.2.1
  cases AffSplit.zero_cases g n hg hg1 Z1 with
  | inr hZ1 =>
    cases AffSplit.zero_cases g n hg hg1 Z2 with
    | inr hZ2 => exact CovAA.cov_aa g n hg hg1 hnf hone E hd X1 Y1 Z1 X2 Y2 Z2 hZ1 hZ2 hP1 hP2 w hwK hm
    | inl e2 =>
      subst e2
      have hev2 : evalK g (eqE E) [X2.1, Y2.1, []] = [] := hP2.2 (eqE E) (List.Mem.head _)
      have hX2 : X2.1 = [] := ZeroZ.z0_x g n hg hg1 hnf E X2 Y2 hev2
      have hY2 : Y2.1 ≠ [] := MapsAny.y_nz X2.1 Y2.1 hX2 hP2.1.2.2
      have eX2 : X2 = (CRing.zero (kRing g n hg hg1)) := Subtype.ext hX2
      subst eX2
      obtain ⟨x1, y1, hx1, hy1, eX1, eY1, h1⟩ := AffPt.aff_pt g n hg hg1 hnf E X1.1 Y1.1 Z1.1 hP1 hZ1
      have m0 := MapsAtO2.maps_aff_O g n hg hg1 hone E ⟨x1, hx1⟩ ⟨y1, hy1⟩
      have m1 := MapsSlot2.maps_O2 g n hg hg1 hnf Y2 hY2 [⟨x1, hx1⟩, ⟨y1, hy1⟩, (CRing.one (kRing g n hg hg1))] rfl (MapsAtO.cov E)
        (CovDeg.cov_deg E) _ m0
      have m2 := MapsAff.maps_aff g n hg hg1 hnf Z1 ⟨x1, hx1⟩ ⟨y1, hy1⟩ hZ1 [(CRing.zero (kRing g n hg hg1)), Y2, (CRing.zero (kRing g n hg hg1))] (MapsAtO.cov E)
        (CovDeg.cov_deg E) _ m1
      rw [← eX1, ← eY1] at m2
      have pw := MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ hxs hwK
        (AffRel.xs_elt g [⟨x1, hx1⟩, ⟨y1, hy1⟩, (CRing.one (kRing g n hg hg1))]) hm m2
      have eXK1 : X1 = CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩ := Subtype.ext eX1
      have eYK1 : Y1 = CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩ := Subtype.ext eY1
      rw [toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) (CRing.zero (kRing g n hg hg1)) Y2, CovAA.toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1 hZ1, eXK1, eYK1]
      have key : WAffAdd.fromPt g (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (Pt.A (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z1 ⟨x1, hx1⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z1)) (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z1 ⟨y1, hy1⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z1))) Pt.O)
          = [x1, y1, kone g] := by
        rw [CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z1 ⟨x1, hx1⟩ hZ1, CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z1 ⟨y1, hy1⟩ hZ1]
        rfl
      exact (congrArg (fun P => PropK g w P) key).mpr pw
  | inl e1 =>
    subst e1
    have hev1 : evalK g (eqE E) [X1.1, Y1.1, []] = [] := hP1.2 (eqE E) (List.Mem.head _)
    have hX1 : X1.1 = [] := ZeroZ.z0_x g n hg hg1 hnf E X1 Y1 hev1
    have hY1 : Y1.1 ≠ [] := MapsAny.y_nz X1.1 Y1.1 hX1 hP1.1.2.2
    have eX1 : X1 = (CRing.zero (kRing g n hg hg1)) := Subtype.ext hX1
    subst eX1
    rw [toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) (CRing.zero (kRing g n hg hg1)) Y1]
    cases AffSplit.zero_cases g n hg hg1 Z2 with
    | inr hZ2 =>
      obtain ⟨x2, y2, hx2, hy2, eX2, eY2, h2⟩ := AffPt.aff_pt g n hg hg1 hnf E X2.1 Y2.1 Z2.1 hP2 hZ2
      have m0 := MapsAtO.maps_O_aff g n hg hg1 hone E ⟨x2, hx2⟩ ⟨y2, hy2⟩
      have m1 := MapsSlot2.maps_aff2 g n hg hg1 hnf Z2 ⟨x2, hx2⟩ ⟨y2, hy2⟩ hZ2 [(CRing.zero (kRing g n hg hg1)), (CRing.one (kRing g n hg hg1)), (CRing.zero (kRing g n hg hg1))] rfl
        (MapsAtO.cov E) (CovDeg.cov_deg E) _ m0
      rw [← eX2, ← eY2] at m1
      have m2 := MapsO.maps_O g n hg hg1 hnf Y1 hY1 [X2, Y2, Z2] (MapsAtO.cov E) (CovDeg.cov_deg E) _ m1
      have pw := MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ hxs hwK
        (AffRel.xs_elt g [⟨x2, hx2⟩, ⟨y2, hy2⟩, (CRing.one (kRing g n hg hg1))]) hm m2
      have eXK2 : X2 = CRing.mul (kRing g n hg hg1) Z2 ⟨x2, hx2⟩ := Subtype.ext eX2
      have eYK2 : Y2 = CRing.mul (kRing g n hg hg1) Z2 ⟨y2, hy2⟩ := Subtype.ext eY2
      rw [CovAA.toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2 hZ2, eXK2, eYK2]
      have key : WAffAdd.fromPt g (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) Pt.O (Pt.A (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z2 ⟨x2, hx2⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z2)) (CRing.mul (kRing g n hg hg1) (CRing.mul (kRing g n hg hg1) Z2 ⟨y2, hy2⟩) ((KFD.kFD g n hg hg1 hnf hone).inv Z2))))
          = [x2, y2, kone g] := by
        rw [CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z2 ⟨x2, hx2⟩ hZ2, CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z2 ⟨y2, hy2⟩ hZ2]
        rfl
      exact (congrArg (fun P => PropK g w P) key).mpr pw
    | inl e2 =>
      subst e2
      have hev2 : evalK g (eqE E) [X2.1, Y2.1, []] = [] := hP2.2 (eqE E) (List.Mem.head _)
      have hX2 : X2.1 = [] := ZeroZ.z0_x g n hg hg1 hnf E X2 Y2 hev2
      have hY2 : Y2.1 ≠ [] := MapsAny.y_nz X2.1 Y2.1 hX2 hP2.1.2.2
      have eX2 : X2 = (CRing.zero (kRing g n hg hg1)) := Subtype.ext hX2
      subst eX2
      have m0 := MapsAtO.maps_O_O g n hg hg1 hone E
      have m1 := MapsSlot2.maps_O2 g n hg hg1 hnf Y2 hY2 [(CRing.zero (kRing g n hg hg1)), (CRing.one (kRing g n hg hg1)), (CRing.zero (kRing g n hg hg1))] rfl (MapsAtO.cov E)
        (CovDeg.cov_deg E) _ m0
      have m2 := MapsO.maps_O g n hg hg1 hnf Y1 hY1 [(CRing.zero (kRing g n hg hg1)), Y2, (CRing.zero (kRing g n hg hg1))] (MapsAtO.cov E) (CovDeg.cov_deg E) _ m1
      have pw := MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ hxs hwK
        (AffRel.xs_elt g [(CRing.zero (kRing g n hg hg1)), (CRing.one (kRing g n hg hg1)), (CRing.zero (kRing g n hg hg1))]) hm m2
      rw [toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) (CRing.zero (kRing g n hg hg1)) Y2]
      exact pw

end

end CovP

#print axioms CovP.toP_O
#print axioms CovP.cov_p
