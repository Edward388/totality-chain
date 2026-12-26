/-
  bsd/SubX3.lean — BSD goal T39F-E1e-8d (the subtraction identity in the chord case when x3 = x2): for affine points
  P1 = (x1, y1), P2 = (x2, y2) with x1 != x2 and chord slope lam, if the chord sum S = P1 + P2 has x3 = x2 then S = -P2
  (y3 = -y2 - a1 x2 - a3, from the chord line), the line is tangent at P2 (bsd/SubTwoK.tan_of_two) and so at -P2 with
  slope lam2 = -lam - a1 (bsd/SubTwoN.tan_neg); s(-P2) /= 0 since Fx /= 0 at a point with s = 0 (bsd/Tors9K.fx_nz,
  disc E /= 0), so the tangent slope at -P2 is lam2 and the doubled point 2(-P2) is (x1, y1) by bsd/SubChord.x4_eq, y4_eq.
  With the value w of (P1, P2) proportional to S = -P2, (w, -P2) goes to P1.
    y3_neg       y3 = -y2 - a1 x2 - a3 when x3 = x2
    slope_uniq   the tangent slope at a point with s /= 0 is unique
    s_nz         s(-P2) /= 0
    sub_x3       the statement
  Lean 4 core plus bsd/SubChord, bsd/SubTan, bsd/SubTwoK, bsd/SubTwoN, bsd/DiscK. Proofs by hand.
-/
import bsd.SubChord
import bsd.SubTan
import bsd.SubTwoK
import bsd.SubTwoN
import bsd.DiscK

namespace SubX3
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr SubChord SubTan

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **When x3 = x2 the chord sum is -P2.** -/
theorem y3_neg (E : WCurve) (x1 y1 x2 y2 lam : Kt g)
    (hl : CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1))
    (eS : x3E g n hg hg1 E lam x1 x2 = x2) :
    y3E g n hg hg1 E lam x1 y1 x2 = NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR) := by
  unfold y3E
  rw [eS]
  show _ = CRing.add KR (CRing.add KR (CRing.neg KR y2) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)))
    (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR)))
  calc _ = CRing.add KR (CRing.neg KR (CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1))))
        (CRing.add KR (CRing.add KR (CRing.neg KR y1) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)))
          (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR)))) := by lib_ring
    _ = _ := by rw [hl]; lib_ring

/-- **The tangent slope at a point with s /= 0 is unique.** -/
theorem slope_uniq (hnf : NF g) (E : WCurve) (x y L L' : Kt g) (hs : (Diag9K.sK g n hg hg1 E x y).1 ≠ [])
    (h : TanEq g n hg hg1 E x y L) (h' : TanEq g n hg hg1 E x y L') : L' = L := by
  have es : CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
      (kofIntK g n hg hg1 E.a3) = Diag9K.sK g n hg hg1 E x y := by
    unfold Diag9K.sK
    lib_ring
  unfold TanEq at h h'
  rw [es] at h h'
  have hz : (kRing g n hg hg1).mul (CRing.add KR L' (CRing.neg KR L)) (Diag9K.sK g n hg hg1 E x y)
      = (kRing g n hg hg1).zero := by
    calc (kRing g n hg hg1).mul (CRing.add KR L' (CRing.neg KR L)) (Diag9K.sK g n hg hg1 E x y)
        = CRing.add KR (CRing.mul KR L' (Diag9K.sK g n hg hg1 E x y))
            (CRing.neg KR (CRing.mul KR L (Diag9K.sK g n hg hg1 E x y))) := by lib_ring
      _ = _ := by rw [h, h']; lib_ring
  match KDom.dom g n hg hg1 hnf _ _ hz with
  | Or.inl h0 =>
    have e0 : CRing.add KR L' (CRing.neg KR L) = CRing.zero KR := Subtype.ext h0
    calc L' = CRing.add KR (CRing.add KR L' (CRing.neg KR L)) L := by lib_ring
      _ = L := by rw [e0]; lib_ring
  | Or.inr h0 => exact absurd h0 hs

/-- **s(-P2) /= 0 when the line through P1, P2 is tangent at -P2 (disc E /= 0).** -/
theorem s_nz (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x y L : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hT : TanEq g n hg hg1 E x y L) :
    (Diag9K.sK g n hg hg1 E x y).1 ≠ [] := fun hs => by
  have hf := Tors9K.fx_nz g n hg hg1 hnf hone E x y h hs (DiscK.delta_nz g n hg hg1 hone E hd)
  have es : CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
      (kofIntK g n hg hg1 E.a3) = Diag9K.sK g n hg hg1 E x y := by
    unfold Diag9K.sK
    lib_ring
  have e0 : Diag9K.sK g n hg hg1 E x y = CRing.zero KR := Subtype.ext hs
  unfold TanEq at hT
  rw [es, e0] at hT
  apply hf
  have ef : Tors9K.fxK g n hg hg1 E x y = CRing.zero KR := by
    unfold Tors9K.fxK Tors9.fxT
    rw [← hT]
    lib_ring
  rw [ef]
  rfl

/-- **The subtraction identity in the chord case when x3 = x2.** -/
theorem sub_x3 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x1 y1 x2 y2 lam : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hdx : x1.1 ≠ x2.1) (hl : CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1))
    (eS : x3E g n hg hg1 E lam x1 x2 = x2) (w : List QP) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w) :
    MapsTo g (MapsAtO.cov E) (w ++ [x2.1, (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)).1, kone g])
      [x1.1, y1.1, kone g] := by
  obtain ⟨pt, mc⟩ := chord_val g n hg hg1 hnf hone E x1 y1 x2 y2 lam h1 h2 hdx hl
  have hx := TrivUnit.kelt3 g _ _ _ x1.2 y1.2 (CRing.one KR).2
  have hx2 := TrivUnit.kelt3 g _ _ _ x2.2 y2.2 (CRing.one KR).2
  have pw : PropK g w [(x3E g n hg hg1 E lam x1 x2).1, (y3E g n hg hg1 E lam x1 y1 x2).1, kone g] :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ (TrivSub.kelt_app g _ _ hx hx2) hw.1.2.1 pt.1.2.1 hm mc
  have eY := y3_neg g n hg hg1 E x1 y1 x2 y2 lam hl eS
  rw [eS, eY] at pw
  have hP2 : PtE g E [x2.1, y2.1, (CRing.one KR).1] := ⟨⟨rfl, hx2, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
      | head => exact h2
      | tail _ h => exact nomatch h⟩
  have hn := NegPt.neg_proj g n hg hg1 hnf E x2 y2 (CRing.one KR) hP2
  have h2' : evalK g (eqE E) [x2.1, (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)).1, kone g] = [] :=
    hn.2 (eqE E) (List.Mem.head _)
  have hT2 := SubTwoK.tan_of_two g n hg hg1 hnf E x1 y1 x2 y2 lam h1 h2 hl eS (fun e => hdx (congrArg Subtype.val e))
  have hTn : TanEq g n hg hg1 E x2 (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) (lam2 g n hg hg1 E lam) :=
    SubTwoN.tan_neg g n hg hg1 E x2 y2 lam hT2
  have hs := s_nz g n hg hg1 hnf hone E hd x2 (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) (lam2 g n hg hg1 E lam) h2' hTn
  obtain ⟨L, hL, _, mc2⟩ := tan_val g n hg hg1 hnf hone E x2 (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) h2' hs
  have eL := slope_uniq g n hg hg1 hnf E x2 (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) (lam2 g n hg hg1 E lam) L hs hTn hL
  rw [eL] at mc2
  have ex : x3E g n hg hg1 E (lam2 g n hg hg1 E lam) x2 x2 = x1 := by
    have t := x4_eq g n hg hg1 E x1 y1 x2 lam
    rw [eS] at t
    exact t
  have ey : y3E g n hg hg1 E (lam2 g n hg hg1 E lam) x2 (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) x2 = y1 := by
    have t := y4_eq g n hg hg1 E x1 y1 x2 lam
    rw [eS, eY] at t
    exact t
  rw [ex, ey] at mc2
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  exact MapsIn1.maps_in1 g n hg hg1 hnf x2 (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) (CRing.one KR)
    W1 W2 W3 [x2, NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR), CRing.one KR] rfl hn.1.2.2 hw.1.2.2
    (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ mc2

end

end SubX3

#print axioms SubX3.y3_neg
#print axioms SubX3.slope_uniq
#print axioms SubX3.s_nz
#print axioms SubX3.sub_x3
