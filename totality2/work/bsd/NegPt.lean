/-
  bsd/NegPt.lean — BSD goal T39F-E1d-2 (the inverse of a point of E(K)): over K = Q[t]/(g) with NF g, for every
  point P = [X : Y : Z] of E(K) the point -P = [X : -Y - a1 X - a3 Z : Z] is a point of E(K). For Z = 0 (then
  X = 0, Y /= 0) it is [0 : -Y : 0] (bsd/PtScale.pt_O); for Z /= 0, P = Z [x : y : 1] and -P = Z [x : v : 1] with
  v = -y - a1 x - a3 on the curve (bsd/NegAff.neg_on, bsd/PtScale.pt_scaled).
    negY        the middle coordinate of -P
    neg_proj    the statement
  Lean 4 core plus bsd/NegAff, bsd/AffPt, bsd/MapsAny. Proofs by hand.
-/
import bsd.NegAff
import bsd.AffPt
import bsd.MapsAny

namespace NegPt
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- The middle coordinate -Y - a1 X - a3 Z of -P. -/
def negY (E : WCurve) (X Y Z : Kt g) : Kt g :=
  CRing.add KR (CRing.add KR (CRing.neg KR Y) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) X)))
    (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) Z))

/-- **-P is a point of E(K).** -/
theorem neg_proj (hnf : NF g) (E : WCurve) (X Y Z : Kt g) (hP : PtE g E [X.1, Y.1, Z.1]) :
    PtE g E [X.1, (negY g n hg hg1 E X Y Z).1, Z.1] := by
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
    have eN : negY g n hg hg1 E X Y Z = CRing.neg KR Y := by
      unfold negY
      rw [eX, eZ]
      lib_ring
    rw [eN, h0]
    have hneg : (CRing.neg KR Y).1 ≠ [] := by
      intro h
      apply hYn
      have e1 : CRing.neg KR Y = CRing.zero KR := Subtype.ext h
      have e2 : Y = CRing.neg KR (CRing.neg KR Y) := by lib_ring
      rw [e2, e1]
      have e3 : CRing.neg KR (CRing.zero KR) = CRing.zero KR := by lib_ring
      rw [e3]
      rfl
    exact PtScale.pt_O g n hg hg1 E (CRing.neg KR Y) hneg
  | cons z zs =>
    have hZn : Z.1 ≠ [] := by
      rw [hz]
      intro h
      exact nomatch h
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X.1 Y.1 Z.1 hP hZn
    have eX : X = CRing.mul KR Z ⟨x, hx⟩ := Subtype.ext ex
    have eY : Y = CRing.mul KR Z ⟨y, hy⟩ := Subtype.ext ey
    have p := PtScale.pt_scaled g n hg hg1 E ⟨x, hx⟩ _ Z (NegAff.neg_on g n hg hg1 E ⟨x, hx⟩ ⟨y, hy⟩ hev) hZn
    have e1 : negY g n hg hg1 E X Y Z
        = CRing.mul KR Z (CRing.add KR (CRing.add KR (CRing.neg KR ⟨y, hy⟩)
          (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) ⟨x, hx⟩))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))) := by
      unfold negY
      rw [eX, eY]
      lib_ring
    have e2 : CRing.mul KR Z (CRing.one KR) = Z := by lib_ring
    rw [e1, ← hz]
    rw [e2] at p
    rw [eX]
    exact p

end

end NegPt

#print axioms NegPt.negY
#print axioms NegPt.neg_proj
