/-
  bsd/SubO.lean — BSD goal T39F-E1e-3 (the subtraction identity when one point is O): the identity
  (P1 + P2) + (-P2) = P1 of bsd/TrivSub.SubId holds for every representative when P2 = O (Z2 = 0: O is a right unit,
  bsd/UnitRight with the slot move bsd/MapsSlot2.maps_O2) and when P1 = O (Z1 = 0: O is a left unit,
  bsd/TrivUnit.unit_rep with bsd/MapsO.maps_O, then P2 + (-P2) = O by bsd/MapsNegP moved to the representative w of
  P2 by bsd/MapsIn1).
    sub_O2   the case Z2 = 0
    sub_O1   the case Z1 = 0
  Lean 4 core plus bsd/TrivSub, bsd/UnitRight, bsd/MapsIn1, bsd/MapsNegP. Proofs by hand.
-/
import bsd.TrivSub
import bsd.UnitRight
import bsd.MapsIn1
import bsd.MapsNegP

namespace SubO
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr
  MapsScale TrivUnit

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **(P1 + O) + (-O) = P1.** -/
theorem sub_O2 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X1 Y1 Z1 X2 Y2 Z2 : Kt g) (w : List QP)
    (hP1 : PtE g E [X1.1, Y1.1, Z1.1]) (hP2 : PtE g E [X2.1, Y2.1, Z2.1]) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w) (hz : Z2.1 = []) :
    MapsTo g (MapsAtO.cov E) (w ++ [X2.1, (NegPt.negY g n hg hg1 E X2 Y2 Z2).1, Z2.1]) [X1.1, Y1.1, Z1.1] := by
  have hev : evalK g (eqE E) [X2.1, Y2.1, []] = [] := by
    have q := hP2.2 (eqE E) (List.Mem.head _)
    rw [hz] at q
    exact q
  have hx0 : X2.1 = [] := ZeroZ.z0_x g n hg hg1 hnf E X2 Y2 hev
  have hnz : ∃ a, a ∈ [X2.1, Y2.1, []] ∧ a ≠ [] := by
    have q := hP2.1.2.2
    rw [hz] at q
    exact q
  have hYn : Y2.1 ≠ [] := MapsAny.y_nz X2.1 Y2.1 hx0 hnz
  have eX : X2 = CRing.zero KR := Subtype.ext hx0
  have eZ : Z2 = CRing.zero KR := Subtype.ext hz
  have eN : NegPt.negY g n hg hg1 E X2 Y2 Z2 = CRing.neg KR Y2 := by
    unfold NegPt.negY
    rw [eX, eZ]
    lib_ring
  have hneg : (CRing.neg KR Y2).1 ≠ [] := by
    intro h
    apply hYn
    have e1 : CRing.neg KR Y2 = CRing.zero KR := Subtype.ext h
    have e2 : Y2 = CRing.neg KR (CRing.neg KR Y2) := by lib_ring
    rw [e2, e1]
    exact congrArg Subtype.val (show CRing.neg KR (CRing.zero KR) = CRing.zero KR by lib_ring)
  -- mu(P1, [0 : Y2 : 0]) = P1
  have m1 := MapsSlot2.maps_O2 g n hg hg1 hnf Y2 hYn [X1, Y1, Z1] rfl (MapsAtO.cov E) (CovDeg.cov_deg E)
    [X1.1, Y1.1, Z1.1] (UnitRight.unit_right g n hg hg1 hnf hone E X1.1 Y1.1 Z1.1 hP1)
  rw [hx0, hz] at hm
  have hx1 := TrivSub.kelt_app g _ _ hP1.1.2.1 (kelt3 g _ _ _ (CRing.zero KR).2 Y2.2 (CRing.zero KR).2)
  have pw : PropK g w [X1.1, Y1.1, Z1.1] :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ hx1 hw.1.2.1 hP1.1.2.1 hm m1
  -- mu(w, [0 : -Y2 : 0]) = w
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  have m2 := MapsSlot2.maps_O2 g n hg hg1 hnf (CRing.neg KR Y2) hneg [W1, W2, W3] rfl (MapsAtO.cov E)
    (CovDeg.cov_deg E) [W1.1, W2.1, W3.1] (UnitRight.unit_right g n hg hg1 hnf hone E W1.1 W2.1 W3.1 hw)
  rw [eN, hx0, hz]
  exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ [W1.1, W2.1, W3.1] [X1.1, Y1.1, Z1.1] hw.1.2.1 hP1.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [W1, W2, W3, CRing.zero KR, CRing.neg KR Y2, CRing.zero KR] tup)
    m2 pw hP1.1.2.2

include hg hg1 in
/-- **(O + P2) + (-P2) = O.** -/
theorem sub_O1 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X1 Y1 Z1 X2 Y2 Z2 : Kt g)
    (w : List QP) (hP1 : PtE g E [X1.1, Y1.1, Z1.1]) (hP2 : PtE g E [X2.1, Y2.1, Z2.1]) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w) (hz : Z1.1 = []) :
    MapsTo g (MapsAtO.cov E) (w ++ [X2.1, (NegPt.negY g n hg hg1 E X2 Y2 Z2).1, Z2.1]) [X1.1, Y1.1, Z1.1] := by
  have hev : evalK g (eqE E) [X1.1, Y1.1, []] = [] := by
    have q := hP1.2 (eqE E) (List.Mem.head _)
    rw [hz] at q
    exact q
  have hx0 : X1.1 = [] := ZeroZ.z0_x g n hg hg1 hnf E X1 Y1 hev
  have hnz : ∃ a, a ∈ [X1.1, Y1.1, []] ∧ a ≠ [] := by
    have q := hP1.1.2.2
    rw [hz] at q
    exact q
  have hYn : Y1.1 ≠ [] := MapsAny.y_nz X1.1 Y1.1 hx0 hnz
  -- mu([0 : Y1 : 0], P2) = P2
  have m1 := MapsO.maps_O g n hg hg1 hnf Y1 hYn [X2, Y2, Z2] (MapsAtO.cov E) (CovDeg.cov_deg E)
    [X2.1, Y2.1, Z2.1] (unit_rep g n hg hg1 hnf hone E X2.1 Y2.1 Z2.1 hP2)
  rw [hx0, hz] at hm
  have hx1 := TrivSub.kelt_app g _ _ (kelt3 g _ _ _ (CRing.zero KR).2 Y1.2 (CRing.zero KR).2) hP2.1.2.1
  have pw : PropK g w [X2.1, Y2.1, Z2.1] :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ hx1 hw.1.2.1 hP2.1.2.1 hm m1
  -- (w, -P2) goes to O
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  have mn := MapsNegP.maps_neg g n hg hg1 hnf hone E hd X2 Y2 Z2 hP2
  have mw := MapsIn1.maps_in1 g n hg hg1 hnf X2 Y2 Z2 W1 W2 W3 [X2, NegPt.negY g n hg hg1 E X2 Y2 Z2, Z2] rfl
    hP2.1.2.2 hw.1.2.2 (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) mn
  -- O is proportional to [0 : Y1 : 0]
  have hP1' := hP1
  rw [hz] at hP1'
  have po := PropScale.prop_symm g n hg hg1 _ _ (PtZero.pt_zero g n hg hg1 hnf E X1.1 Y1.1 hP1')
  rw [hz]
  exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ (OK g) [X1.1, Y1.1, []]
    (kelt3 g _ _ _ (CRing.zero KR).2 (CRing.one KR).2 (CRing.zero KR).2)
    (kelt3 g _ _ _ X1.2 Y1.2 (CRing.zero KR).2)
    (fun tup _ => MapsScale.val_K g n hg hg1 [W1, W2, W3, X2, NegPt.negY g n hg hg1 E X2 Y2 Z2, Z2] tup)
    mw po ⟨Y1.1, List.Mem.tail _ (List.Mem.head _), hYn⟩

end

end SubO

#print axioms SubO.sub_O2
#print axioms SubO.sub_O1
