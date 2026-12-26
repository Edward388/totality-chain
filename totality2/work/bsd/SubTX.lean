/-
  bsd/SubTX.lean — BSD goal T39F-E1e-9a (the subtraction identity in the tangent case when x(2P) = x): for an affine
  point P = (x, y) with s = 2y + a1 x + a3 /= 0 and tangent slope L, if the doubled point 2P has x3 = x then 2P = -P
  (bsd/SubX3.y3_neg with both points P), the tangent at -P has slope -L - a1 (bsd/SubTwoN.tan_neg, unique by
  bsd/SubX3.slope_uniq) and 2(-P) = P (bsd/SubChord.x4_eq, y4_eq). With the value w of (P, P) proportional to -P,
  (w, -P) goes to P.
    sub_tx       the statement
  Lean 4 core plus bsd/SubX3. Proofs by hand.
-/
import bsd.SubX3

namespace SubTX
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr SubChord SubTan SubX3

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The subtraction identity in the tangent case when x(2P) = x.** -/
theorem sub_tx (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs0 : (Diag9K.sK g n hg hg1 E x y).1 ≠ [])
    (heS : ∀ L : Kt g, TanEq g n hg hg1 E x y L → x3E g n hg hg1 E L x x = x) (w : List QP) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([x, y, CRing.one KR, x, y, CRing.one KR].map Subtype.val) w) :
    MapsTo g (MapsAtO.cov E) (w ++ [x.1, (NegPt.negY g n hg hg1 E x y (CRing.one KR)).1, kone g])
      [x.1, y.1, kone g] := by
  obtain ⟨L, hT, pt, mc⟩ := tan_val g n hg hg1 hnf hone E x y h hs0
  have eS := heS L hT
  have hx := TrivUnit.kelt3 g _ _ _ x.2 y.2 (CRing.one KR).2
  have pw : PropK g w [(x3E g n hg hg1 E L x x).1, (y3E g n hg hg1 E L x y x).1, kone g] :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ (TrivSub.kelt_app g _ _ hx hx) hw.1.2.1 pt.1.2.1 hm mc
  have hl0 : CRing.mul KR L (CRing.add KR x (CRing.neg KR x)) = CRing.add KR y (CRing.neg KR y) := by lib_ring
  have eY := y3_neg g n hg hg1 E x y x y L hl0 eS
  rw [eS, eY] at pw
  have hP : PtE g E [x.1, y.1, (CRing.one KR).1] := ⟨⟨rfl, hx, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
      | head => exact h
      | tail _ h' => exact nomatch h'⟩
  have hn := NegPt.neg_proj g n hg hg1 hnf E x y (CRing.one KR) hP
  have h' : evalK g (eqE E) [x.1, (NegPt.negY g n hg hg1 E x y (CRing.one KR)).1, kone g] = [] :=
    hn.2 (eqE E) (List.Mem.head _)
  have hTn : TanEq g n hg hg1 E x (NegPt.negY g n hg hg1 E x y (CRing.one KR)) (lam2 g n hg hg1 E L) :=
    SubTwoN.tan_neg g n hg hg1 E x y L hT
  have hs := s_nz g n hg hg1 hnf hone E hd x (NegPt.negY g n hg hg1 E x y (CRing.one KR)) (lam2 g n hg hg1 E L) h' hTn
  obtain ⟨L', hL', _, mc2⟩ := tan_val g n hg hg1 hnf hone E x (NegPt.negY g n hg hg1 E x y (CRing.one KR)) h' hs
  have eL := slope_uniq g n hg hg1 hnf E x (NegPt.negY g n hg hg1 E x y (CRing.one KR)) (lam2 g n hg hg1 E L) L' hs hTn hL'
  rw [eL] at mc2
  have ex : x3E g n hg hg1 E (lam2 g n hg hg1 E L) x x = x := by
    have t := x4_eq g n hg hg1 E x y x L
    rw [eS] at t
    exact t
  have ey : y3E g n hg hg1 E (lam2 g n hg hg1 E L) x (NegPt.negY g n hg hg1 E x y (CRing.one KR)) x = y := by
    have t := y4_eq g n hg hg1 E x y x L
    rw [eS, eY] at t
    exact t
  rw [ex, ey] at mc2
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  exact MapsIn1.maps_in1 g n hg hg1 hnf x (NegPt.negY g n hg hg1 E x y (CRing.one KR)) (CRing.one KR)
    W1 W2 W3 [x, NegPt.negY g n hg hg1 E x y (CRing.one KR), CRing.one KR] rfl hn.1.2.2 hw.1.2.2
    (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ mc2

end

end SubTX

#print axioms SubTX.sub_tx
