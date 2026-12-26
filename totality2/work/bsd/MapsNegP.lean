/-
  bsd/MapsNegP.lean — BSD goal T39F-E1d-4 (P + (-P) = O for every representative): over K = Q[t]/(g), NF g, for a
  curve with nonzero discriminant and every representative [X : Y : Z] of a point of E(K), the cover cov E sends
  ([X : Y : Z], [X : -Y - a1 X - a3 Z : Z]) to O. For Z = 0 (X = 0, Y /= 0) from (O, O) by the slot moves
  bsd/MapsO.maps_O and bsd/MapsSlot2.maps_O2; for Z /= 0 from the affine case bsd/MapsNeg.maps_neg_aff by the
  scalings bsd/MapsAff.maps_aff and bsd/MapsSlot2.maps_aff2.
    maps_neg     the statement
  Lean 4 core plus bsd/MapsNeg, bsd/NegPt. Proofs by hand.
-/
import bsd.MapsNeg
import bsd.NegPt
import bsd.CovDeg
import bsd.MapsSlot2

namespace MapsNegP
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The cover sends (P, -P) to O for every representative of every point of E(K).** -/
theorem maps_neg (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X Y Z : Kt g)
    (hP : PtE g E [X.1, Y.1, Z.1]) :
    MapsTo g (MapsAtO.cov E) ([X.1, Y.1, Z.1] ++ [X.1, (NegPt.negY g n hg hg1 E X Y Z).1, Z.1]) (OK g) := by
  cases hz : Z.1 with
  | nil =>
    have eZ : Z = CRing.zero KR := Subtype.ext hz
    have hev : evalK g (eqE E) [X.1, Y.1, []] = [] := by
      have q := hP.2 (eqE E) (List.Mem.head _)
      rw [hz] at q
      exact q
    have h0 : X.1 = [] := ZeroZ.z0_x g n hg hg1 hnf E X Y hev
    have hnz : ∃ a, a ∈ [X.1, Y.1, []] ∧ a ≠ [] := by
      have q := hP.1.2.2
      rw [hz] at q
      exact q
    have hYn : Y.1 ≠ [] := MapsAny.y_nz X.1 Y.1 h0 hnz
    have eX : X = CRing.zero KR := Subtype.ext h0
    have eN : NegPt.negY g n hg hg1 E X Y Z = CRing.neg KR Y := by
      unfold NegPt.negY
      rw [eX, eZ]
      lib_ring
    have hneg : (CRing.neg KR Y).1 ≠ [] := by
      intro h
      apply hYn
      have e1 : CRing.neg KR Y = CRing.zero KR := Subtype.ext h
      have e2 : Y = CRing.neg KR (CRing.neg KR Y) := by lib_ring
      rw [e2, e1]
      have e3 : CRing.neg KR (CRing.zero KR) = CRing.zero KR := by lib_ring
      rw [e3]
      rfl
    have m1 := MapsO.maps_O g n hg hg1 hnf Y hYn [CRing.zero KR, CRing.one KR, CRing.zero KR] (MapsAtO.cov E)
      (CovDeg.cov_deg E) (OK g) (MapsAtO.maps_O_O g n hg hg1 hone E)
    have m2 := MapsSlot2.maps_O2 g n hg hg1 hnf (CRing.neg KR Y) hneg [CRing.zero KR, Y, CRing.zero KR] rfl
      (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) m1
    rw [eN, h0]
    exact m2
  | cons z zs =>
    have hZn : Z.1 ≠ [] := by
      rw [hz]
      intro h
      exact nomatch h
    obtain ⟨x, u, hx, hu, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X.1 Y.1 Z.1 hP hZn
    have eX : X = CRing.mul KR Z ⟨x, hx⟩ := Subtype.ext ex
    have eY : Y = CRing.mul KR Z ⟨u, hu⟩ := Subtype.ext ey
    have e1 : NegPt.negY g n hg hg1 E X Y Z = CRing.mul KR Z (MapsOpp.negY g n hg hg1 E ⟨x, hx⟩ ⟨u, hu⟩) := by
      unfold NegPt.negY MapsOpp.negY
      rw [eX, eY]
      lib_ring
    have m0 := MapsNeg.maps_neg_aff g n hg hg1 hnf hone E hd ⟨x, hx⟩ ⟨u, hu⟩ hev
    have m1 := MapsAff.maps_aff g n hg hg1 hnf Z ⟨x, hx⟩ ⟨u, hu⟩ hZn
      [⟨x, hx⟩, MapsOpp.negY g n hg hg1 E ⟨x, hx⟩ ⟨u, hu⟩, CRing.one KR] (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) m0
    have m2 := MapsSlot2.maps_aff2 g n hg hg1 hnf Z ⟨x, hx⟩ (MapsOpp.negY g n hg hg1 E ⟨x, hx⟩ ⟨u, hu⟩) hZn
      [CRing.mul KR Z ⟨x, hx⟩, CRing.mul KR Z ⟨u, hu⟩, Z] rfl (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) m1
    rw [e1, ← hz]
    rw [eX, eY]
    exact m2

end

end MapsNegP

#print axioms MapsNegP.maps_neg
