/-
  bsd/UnitRight.lean — BSD goal T39F-E1e-1 (O is a right unit of the cover): for every representative [X, Y, Z] of a
  point of E(K), the addition cover cov E sends ([X, Y, Z], O) to [X, Y, Z]. For Z = 0 from (O, O) by the slot move
  bsd/MapsO.maps_O; for Z /= 0 from the affine value bsd/MapsAtO2.maps_aff_O scaled by bsd/MapsAff.maps_aff. The
  mirror of bsd/TrivUnit.unit_rep; used for the O-cases of the subtraction identity (bsd/TrivSub.SubId).
    unit_right   the statement
  Lean 4 core plus bsd/TrivUnit, bsd/MapsAtO2, bsd/MapsAff. Proofs by hand.
-/
import bsd.TrivUnit
import bsd.MapsAtO2
import bsd.MapsAff

namespace UnitRight
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale TrivUnit

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **The cover sends (c, O) to c for every representative c = [X, Y, Z] of a point of E(K).** -/
theorem unit_right (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X Y Z : QP) (hc : PtE g E [X, Y, Z]) :
    MapsTo g (MapsAtO.cov E) ([X, Y, Z] ++ OK g) [X, Y, Z] := by
  have hX : KElt g X := hc.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hc.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  have hOK : ∀ x, x ∈ OK g → KElt g x :=
    kelt3 g _ _ _ (CRing.zero KR).2 (CRing.one KR).2 (CRing.zero KR).2
  match Z, hc with
  | [], hc =>
    have hev : evalK g (eqE E) [X, Y, []] = [] := hc.2 (eqE E) (List.Mem.head _)
    have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
    have hYn : Y ≠ [] := MapsAny.y_nz X Y h0 hc.1.2.2
    have pz := PropScale.prop_symm g n hg hg1 _ _ (PtZero.pt_zero g n hg hg1 hnf E X Y hc)
    have m := MapsO.maps_O g n hg hg1 hnf ⟨Y, hY⟩ hYn [CRing.zero KR, CRing.one KR, CRing.zero KR]
      (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) (MapsAtO.maps_O_O g n hg hg1 hone E)
    rw [h0] at pz ⊢
    exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ (OK g) [[], Y, []] hOK
      (kelt3 g _ _ _ (CRing.zero KR).2 hY (CRing.zero KR).2)
      (fun tup _ => MapsScale.val_K g n hg hg1 [CRing.zero KR, ⟨Y, hY⟩, CRing.zero KR, CRing.zero KR, CRing.one KR,
        CRing.zero KR] tup) m pz ⟨Y, List.Mem.tail _ (List.Mem.head _), hYn⟩
  | z :: zs, hc =>
    have hZ : KElt g (z :: zs) := hc.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, _⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hc (fun h => nomatch h)
    have m : MapsTo g (MapsAtO.cov E)
        ([kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs] ++ [CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)
        [x, y, kone g] :=
      MapsAff.maps_aff g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h)
        [CRing.zero KR, CRing.one KR, CRing.zero KR] (MapsAtO.cov E) (CovDeg.cov_deg E) _
        (MapsAtO2.maps_aff_O g n hg hg1 hone E ⟨x, hx⟩ ⟨y, hy⟩)
    rw [← ex, ← ey] at m
    have pr := PropScale.prop_scale_r g n hg hg1 (z :: zs) [x, y, kone g] [x, y, kone g]
      (PtCases.prop_refl g n hg hg1 [x, y, kone g])
    have e : [x, y, kone g].map (fun a => kmul g a (z :: zs)) = [X, Y, z :: zs] := by
      show [kmul g x (z :: zs), kmul g y (z :: zs), kmul g (kone g) (z :: zs)] = [X, Y, z :: zs]
      rw [ex, ey, kmul_comm g n hg hg1 x (z :: zs), kmul_comm g n hg hg1 y (z :: zs),
        kmul_comm g n hg hg1 (kone g) (z :: zs), kmul_one g n hg hg1 (z :: zs) hZ]
    rw [e] at pr
    exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ [x, y, kone g] [X, Y, z :: zs]
      (kelt3 g _ _ _ hx hy (CRing.one KR).2) hc.1.2.1
      (fun tup _ => MapsScale.val_K g n hg hg1 [⟨X, hX⟩, ⟨Y, hY⟩, ⟨z :: zs, hZ⟩, CRing.zero KR, CRing.one KR,
        CRing.zero KR] tup) m pr hc.1.2.2

end

end UnitRight

#print axioms UnitRight.unit_right
