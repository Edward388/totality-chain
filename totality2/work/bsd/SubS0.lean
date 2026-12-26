/-
  bsd/SubS0.lean — BSD goal T39F-E1e-9b (the subtraction identity for a point of order two): for an affine point
  P = (x, y) with s = 2y + a1 x + a3 = 0 (disc E /= 0), the cover sends (P, P) to O (bsd/DiscK.maps_tors'), so the value
  w of (P, P) is proportional to O; -P = P since -y - a1 x - a3 = y - s; and (O, P) goes to P (bsd/TrivUnit.unit_rep),
  hence (w, -P) goes to P (bsd/MapsIn1).
    neg_s0       -P = P when s = 0
    sub_s0       the statement
  Lean 4 core plus bsd/SubX3, bsd/TrivUnit, bsd/MapsPairP. Proofs by hand.
-/
import bsd.SubX3
import bsd.TrivUnit
import bsd.MapsPairP

namespace SubS0
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr SubChord SubTan SubX3

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **-P = P when s = 0.** -/
theorem neg_s0 (E : WCurve) (x y : Kt g) (hs : (Diag9K.sK g n hg hg1 E x y).1 = []) :
    NegPt.negY g n hg hg1 E x y (CRing.one KR) = y := by
  have e0 : Diag9K.sK g n hg hg1 E x y = CRing.zero KR := Subtype.ext hs
  calc NegPt.negY g n hg hg1 E x y (CRing.one KR) = CRing.add KR y (CRing.neg KR (Diag9K.sK g n hg hg1 E x y)) := by
        unfold NegPt.negY Diag9K.sK
        lib_ring
    _ = y := by rw [e0]; lib_ring

/-- **The subtraction identity for a point of order two.** -/
theorem sub_s0 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 = [])
    (w : List QP) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([x, y, CRing.one KR, x, y, CRing.one KR].map Subtype.val) w) :
    MapsTo g (MapsAtO.cov E) (w ++ [x.1, (NegPt.negY g n hg hg1 E x y (CRing.one KR)).1, kone g])
      [x.1, y.1, kone g] := by
  have mc := DiscK.maps_tors' g n hg hg1 hnf hone E hd x y h hs
  have hO := MapsPairP.okP g n hg hg1 hone E
  have hx := TrivUnit.kelt3 g _ _ _ x.2 y.2 (CRing.one KR).2
  have pw : PropK g w (OK g) :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ (TrivSub.kelt_app g _ _ hx hx) hw.1.2.1 hO.1.2.1 hm mc
  rw [neg_s0 g n hg hg1 E x y hs]
  have hP : PtE g E [x.1, y.1, kone g] := ⟨⟨rfl, hx, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
      | head => exact h
      | tail _ h' => exact nomatch h'⟩
  have hu := TrivUnit.unit_rep g n hg hg1 hnf hone E x.1 y.1 (kone g) hP
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  exact MapsIn1.maps_in1 g n hg hg1 hnf (CRing.zero KR) (CRing.one KR) (CRing.zero KR)
    W1 W2 W3 [x, y, CRing.one KR] rfl hO.1.2.2 hw.1.2.2
    (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ hu

end

end SubS0

#print axioms SubS0.neg_s0
#print axioms SubS0.sub_s0
