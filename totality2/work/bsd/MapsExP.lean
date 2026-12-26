/-
  bsd/MapsExP.lean — BSD goal T39F-E1c-4 -20 (the value of the cover is a point of E(K)): bsd/MapsEx with a
  property P of the value w carried through the transports between representatives (the transports keep w), and for
  P = PtE g E: the canonical pairs (O, O), (O, affine), (affine, O) have values [0 : 1 : 0], [x : y : 1] that are
  points of E(K) (bsd/PtScale.pt_O, bsd/ChordPt.pt_aff), so every pair of points has a value that is a point of
  E(K), given the same for the affine pairs (hpair, the chord, tangent, torsion and opposite branches).
    slot1P, slot2P   the slots of bsd/MapsEx with P
    maps_exP         the statement
  Lean 4 core plus bsd/MapsEx, bsd/ChordPt. Proofs by hand.
-/
import bsd.MapsEx
import bsd.ChordPt

namespace MapsExP
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **First slot, with a property P of the value carried along.** -/
theorem slot1P (P : List QP → Prop) (hnf : NF g) (E : WCurve) (X Y Z : QP) (hP : PtE g E [X, Y, Z]) (C : List (Kt g))
    (hC : C.length = 3)
    (hO : ∃ w, P w ∧ MapsTo g (MapsAtO.cov E) (([(kRing g n hg hg1).zero, (kRing g n hg hg1).one,
      (kRing g n hg hg1).zero] ++ C).map Subtype.val) w)
    (hA : ∀ x y : Kt g, evalK g (eqE E) [x.1, y.1, kone g] = [] →
      ∃ w, P w ∧ MapsTo g (MapsAtO.cov E) (([x, y, (kRing g n hg hg1).one] ++ C).map Subtype.val) w) :
    ∃ w, P w ∧ MapsTo g (MapsAtO.cov E) ([X, Y, Z] ++ C.map Subtype.val) w := by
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
    obtain ⟨w, pw, hw⟩ := hO
    rw [h0]
    exact ⟨w, pw, MapsO.maps_O g n hg hg1 hnf ⟨Y, hY⟩ hYn C (MapsAtO.cov E) hdeg w hw⟩
  | z :: zs, hP =>
    have hZ : KElt g (z :: zs) := hP.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hP (fun h => nomatch h)
    obtain ⟨w, pw, hw⟩ := hA ⟨x, hx⟩ ⟨y, hy⟩ hev
    have m : MapsTo g (MapsAtO.cov E) ([kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs] ++ C.map Subtype.val) w :=
      MapsAff.maps_aff g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h) C (MapsAtO.cov E) hdeg w hw
    rw [← ex, ← ey] at m
    exact ⟨w, pw, m⟩

include hg hg1 in
/-- **Second slot, with a property P of the value carried along.** -/
theorem slot2P (P : List QP → Prop) (hnf : NF g) (E : WCurve) (X Y Z : QP) (hP : PtE g E [X, Y, Z]) (C : List (Kt g))
    (hC : C.length = 3)
    (hO : ∃ w, P w ∧ MapsTo g (MapsAtO.cov E) ((C ++ [(kRing g n hg hg1).zero, (kRing g n hg hg1).one,
      (kRing g n hg hg1).zero]).map Subtype.val) w)
    (hA : ∀ x y : Kt g, evalK g (eqE E) [x.1, y.1, kone g] = [] →
      ∃ w, P w ∧ MapsTo g (MapsAtO.cov E) ((C ++ [x, y, (kRing g n hg hg1).one]).map Subtype.val) w) :
    ∃ w, P w ∧ MapsTo g (MapsAtO.cov E) (C.map Subtype.val ++ [X, Y, Z]) w := by
  have hX : KElt g X := hP.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hP.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  match Z, hP with
  | [], hP =>
    have hev : evalK g (eqE E) [X, Y, []] = [] := hP.2 (eqE E) (List.Mem.head _)
    have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
    have hYn : Y ≠ [] := MapsAny.y_nz X Y h0 hP.1.2.2
    obtain ⟨w, pw, hw⟩ := hO
    rw [h0]
    exact ⟨w, pw, MapsSlot2.maps_O2 g n hg hg1 hnf ⟨Y, hY⟩ hYn C hC (MapsAtO.cov E) (CovDeg.cov_deg E) w hw⟩
  | z :: zs, hP =>
    have hZ : KElt g (z :: zs) := hP.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hP (fun h => nomatch h)
    obtain ⟨w, pw, hw⟩ := hA ⟨x, hx⟩ ⟨y, hy⟩ hev
    have m : MapsTo g (MapsAtO.cov E) (C.map Subtype.val ++ [kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs]) w :=
      MapsSlot2.maps_aff2 g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h) C hC (MapsAtO.cov E)
        (CovDeg.cov_deg E) w hw
    rw [← ex, ← ey] at m
    exact ⟨w, pw, m⟩

include hg hg1 in
/-- **Every pair of points of E(K) has a value of the cover that is a point of E(K).** -/
theorem maps_exP (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X1 Y1 Z1 X2 Y2 Z2 : QP)
    (hP : PtE g E [X1, Y1, Z1]) (hQ : PtE g E [X2, Y2, Z2])
    (hpair : ∀ x1 y1 x2 y2 : Kt g, evalK g (eqE E) [x1.1, y1.1, kone g] = [] →
      evalK g (eqE E) [x2.1, y2.1, kone g] = [] →
      ∃ w, PtE g E w ∧ MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w) :
    ∃ w, PtE g E w ∧ MapsTo g (MapsAtO.cov E) ([X1, Y1, Z1] ++ [X2, Y2, Z2]) w := by
  have hX2 : KElt g X2 := hQ.1.2.1 X2 (List.Mem.head _)
  have hY2 : KElt g Y2 := hQ.1.2.1 Y2 (List.Mem.tail _ (List.Mem.head _))
  have hZ2 : KElt g Z2 := hQ.1.2.1 Z2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  exact slot1P g n hg hg1 (PtE g E) hnf E X1 Y1 Z1 hP [⟨X2, hX2⟩, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩] rfl
    (slot2P g n hg hg1 (PtE g E) hnf E X2 Y2 Z2 hQ
      [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero] rfl
      ⟨_, PtScale.pt_O g n hg hg1 E (CRing.one KR) hone, MapsAtO.maps_O_O g n hg hg1 hone E⟩
      (fun x2 y2 h2 => ⟨_, ChordPt.pt_aff g n hg hg1 hone E x2 y2 h2, MapsAtO.maps_O_aff g n hg hg1 hone E x2 y2⟩))
    (fun x1 y1 h1 => slot2P g n hg hg1 (PtE g E) hnf E X2 Y2 Z2 hQ [x1, y1, (kRing g n hg hg1).one] rfl
      ⟨_, ChordPt.pt_aff g n hg hg1 hone E x1 y1 h1, MapsAtO2.maps_aff_O g n hg hg1 hone E x1 y1⟩
      (fun x2 y2 h2 => hpair x1 y1 x2 y2 h1 h2))

end

end MapsExP

#print axioms MapsExP.slot1P
#print axioms MapsExP.slot2P
#print axioms MapsExP.maps_exP
