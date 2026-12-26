/-
  bsd/MapsEx.lean — BSD goal T39F-E1c-4 -17 (the cover is defined at every pair of points): over K = Q[t]/(g),
  g irreducible, for a curve E with nonzero discriminant and any two points P = [X1 : Y1 : Z1], Q = [X2 : Y2 : Z2]
  of E(K), given by any representatives, the cover cov E = [L9, L6] sends (P, Q) to some w.
  Each point is O (Z = 0: then X = 0, Y nonzero, bsd/ZeroZ) or Z [x : y : 1] with (x, y) on the affine curve
  (bsd/AffPt); the value moves between representatives by the transports (bsd/MapsO, bsd/MapsAff for the first
  point, bsd/MapsSlot2 for the second; bihomogeneity bsd/CovDeg), and on canonical pairs it exists:
  (O, O), (O, affine) (bsd/MapsAtO), (affine, O) (bsd/MapsAtO2), (affine, affine) (bsd/MapsPair).
    slot1     from O and the affine points to every point in the first slot
    slot2     the same in the second slot
    maps_ex   the statement
  Lean 4 core plus bsd/MapsPair, bsd/MapsSlot2, bsd/CovDeg, bsd/MapsAtO2, bsd/MapsAny. Proofs by hand.
-/
import bsd.MapsPair
import bsd.MapsSlot2
import bsd.CovDeg
import bsd.MapsAtO2
import bsd.MapsAny

namespace MapsEx
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **First slot: from O and the affine points to every point.** -/
theorem slot1 (hnf : NF g) (E : WCurve) (X Y Z : QP) (hP : PtE g E [X, Y, Z]) (C : List (Kt g))
    (hC : C.length = 3)
    (hO : ∃ w, MapsTo g (MapsAtO.cov E) (([(kRing g n hg hg1).zero, (kRing g n hg hg1).one,
      (kRing g n hg hg1).zero] ++ C).map Subtype.val) w)
    (hA : ∀ x y : Kt g, evalK g (eqE E) [x.1, y.1, kone g] = [] →
      ∃ w, MapsTo g (MapsAtO.cov E) (([x, y, (kRing g n hg hg1).one] ++ C).map Subtype.val) w) :
    ∃ w, MapsTo g (MapsAtO.cov E) ([X, Y, Z] ++ C.map Subtype.val) w := by
  have hdeg : ∀ tup, tup ∈ MapsAtO.cov E → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + C.length) := by
    rw [hC]
    exact CovDeg.cov_deg E
  have hX : KElt g X := hP.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hP.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  match Z, hP with
  | [], hP =>
    have hev : evalK g (eqE E) [X, Y, []] = [] := hP.2 (eqE E) (List.Mem.head _)
    have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
    have hYn : Y ≠ [] := MapsAny.y_nz X Y h0 hP.1.2.2
    obtain ⟨w, hw⟩ := hO
    rw [h0]
    exact ⟨w, MapsO.maps_O g n hg hg1 hnf ⟨Y, hY⟩ hYn C (MapsAtO.cov E) hdeg w hw⟩
  | z :: zs, hP =>
    have hZ : KElt g (z :: zs) := hP.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hP (fun h => nomatch h)
    obtain ⟨w, hw⟩ := hA ⟨x, hx⟩ ⟨y, hy⟩ hev
    have m : MapsTo g (MapsAtO.cov E) ([kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs] ++ C.map Subtype.val) w :=
      MapsAff.maps_aff g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h) C (MapsAtO.cov E) hdeg w hw
    rw [← ex, ← ey] at m
    exact ⟨w, m⟩

include hg hg1 in
/-- **Second slot: from O and the affine points to every point.** -/
theorem slot2 (hnf : NF g) (E : WCurve) (X Y Z : QP) (hP : PtE g E [X, Y, Z]) (C : List (Kt g))
    (hC : C.length = 3)
    (hO : ∃ w, MapsTo g (MapsAtO.cov E) ((C ++ [(kRing g n hg hg1).zero, (kRing g n hg hg1).one,
      (kRing g n hg hg1).zero]).map Subtype.val) w)
    (hA : ∀ x y : Kt g, evalK g (eqE E) [x.1, y.1, kone g] = [] →
      ∃ w, MapsTo g (MapsAtO.cov E) ((C ++ [x, y, (kRing g n hg hg1).one]).map Subtype.val) w) :
    ∃ w, MapsTo g (MapsAtO.cov E) (C.map Subtype.val ++ [X, Y, Z]) w := by
  have hX : KElt g X := hP.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hP.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  match Z, hP with
  | [], hP =>
    have hev : evalK g (eqE E) [X, Y, []] = [] := hP.2 (eqE E) (List.Mem.head _)
    have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
    have hYn : Y ≠ [] := MapsAny.y_nz X Y h0 hP.1.2.2
    obtain ⟨w, hw⟩ := hO
    rw [h0]
    exact ⟨w, MapsSlot2.maps_O2 g n hg hg1 hnf ⟨Y, hY⟩ hYn C hC (MapsAtO.cov E) (CovDeg.cov_deg E) w hw⟩
  | z :: zs, hP =>
    have hZ : KElt g (z :: zs) := hP.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hP (fun h => nomatch h)
    obtain ⟨w, hw⟩ := hA ⟨x, hx⟩ ⟨y, hy⟩ hev
    have m : MapsTo g (MapsAtO.cov E) (C.map Subtype.val ++ [kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs]) w :=
      MapsSlot2.maps_aff2 g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h) C hC (MapsAtO.cov E)
        (CovDeg.cov_deg E) w hw
    rw [← ex, ← ey] at m
    exact ⟨w, m⟩

include hg hg1 in
/-- **The cover is defined at every pair of points of E(K).** -/
theorem maps_ex (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X1 Y1 Z1 X2 Y2 Z2 : QP)
    (hP : PtE g E [X1, Y1, Z1]) (hQ : PtE g E [X2, Y2, Z2]) :
    ∃ w, MapsTo g (MapsAtO.cov E) ([X1, Y1, Z1] ++ [X2, Y2, Z2]) w := by
  have hX2 : KElt g X2 := hQ.1.2.1 X2 (List.Mem.head _)
  have hY2 : KElt g Y2 := hQ.1.2.1 Y2 (List.Mem.tail _ (List.Mem.head _))
  have hZ2 : KElt g Z2 := hQ.1.2.1 Z2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  exact slot1 g n hg hg1 hnf E X1 Y1 Z1 hP [⟨X2, hX2⟩, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩] rfl
    (slot2 g n hg hg1 hnf E X2 Y2 Z2 hQ [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero] rfl
      ⟨_, MapsAtO.maps_O_O g n hg hg1 hone E⟩
      (fun x2 y2 _ => ⟨_, MapsAtO.maps_O_aff g n hg hg1 hone E x2 y2⟩))
    (fun x1 y1 h1 => slot2 g n hg hg1 hnf E X2 Y2 Z2 hQ [x1, y1, (kRing g n hg hg1).one] rfl
      ⟨_, MapsAtO2.maps_aff_O g n hg hg1 hone E x1 y1⟩
      (fun x2 y2 h2 => MapsPair.maps_pair g n hg hg1 hnf hone E hd x1 y1 x2 y2 h1 h2))

end

end MapsEx

#print axioms MapsEx.slot1
#print axioms MapsEx.slot2
#print axioms MapsEx.maps_ex
