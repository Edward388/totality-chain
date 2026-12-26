/-
  bsd/SubAffK.lean — BSD goal T39F-E1e-9 (the subtraction identity at affine representatives [x : y : 1]): for affine
  points P1 = (x1, y1), P2 = (x2, y2) of E(K) (disc E /= 0) and any value w of the cover at (P1, P2),
  (w, -P2) goes to P1. Cases as in bsd/MapsPairP:
    x1 /= x2, x3 /= x2           bsd/SubChord.sub_chord
    x1 /= x2, x3 = x2            bsd/SubX3.sub_x3
    P2 = -P1                     bsd/SubOpp.sub_opp
    P1 = P2, s /= 0, x(2P) /= x  bsd/SubTan.sub_tan
    P1 = P2, s /= 0, x(2P) = x   bsd/SubTX.sub_tx
    P1 = P2, s = 0               bsd/SubS0.sub_s0
    opp_eq       MapsOpp.negY x y = NegPt.negY x y 1
    sub_affK     the statement
  Lean 4 core plus bsd/SubTX, bsd/SubS0, bsd/SubOpp, bsd/PtCases. Proofs by hand.
-/
import bsd.SubTX
import bsd.SubS0
import bsd.SubOpp
import bsd.PtCases

namespace SubAffK
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr SubChord SubTan SubX3

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem opp_eq (E : WCurve) (x y : Kt g) :
    MapsOpp.negY g n hg hg1 E x y = NegPt.negY g n hg hg1 E x y (CRing.one KR) := by
  unfold MapsOpp.negY NegPt.negY
  lib_ring

/-- **The subtraction identity at affine representatives.** -/
theorem sub_affK (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (w : List QP) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w) :
    MapsTo g (MapsAtO.cov E) (w ++ [x2.1, (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)).1, kone g])
      [x1.1, y1.1, kone g] := by
  match AffSplit.x_cases g n hg hg1 x1 x2 with
  | Or.inr hdx =>
    obtain ⟨lam, hlK, hlam⟩ := LamEx.lam_chord g n hg hg1 hnf x1 y1 x2 y2 hdx
    have hl : CRing.mul KR ⟨lam, hlK⟩ (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1) :=
      Subtype.ext hlam
    match AffSplit.x_cases g n hg hg1 (x3E g n hg hg1 E ⟨lam, hlK⟩ x1 x2) x2 with
    | Or.inl eS => exact sub_x3 g n hg hg1 hnf hone E hd x1 y1 x2 y2 ⟨lam, hlK⟩ h1 h2 hdx hl eS w hw hm
    | Or.inr hd2 => exact sub_chord g n hg hg1 hnf hone E x1 y1 x2 y2 ⟨lam, hlK⟩ h1 h2 hdx hl hd2 w hw hm
  | Or.inl ex =>
    subst ex
    match MapsPair.two_roots g n hg hg1 hnf E x1 y1 y2 h1 h2 with
    | Or.inl ey =>
      subst ey
      match AffSplit.zero_cases g n hg hg1 (Diag9K.sK g n hg hg1 E x1 y1) with
      | Or.inl hs => exact SubS0.sub_s0 g n hg hg1 hnf hone E hd x1 y1 h1 (congrArg Subtype.val hs) w hw hm
      | Or.inr hs =>
        obtain ⟨L, hT, _, _⟩ := tan_val g n hg hg1 hnf hone E x1 y1 h1 hs
        match AffSplit.x_cases g n hg hg1 (x3E g n hg hg1 E L x1 x1) x1 with
        | Or.inl eS =>
          exact SubTX.sub_tx g n hg hg1 hnf hone E hd x1 y1 h1 hs (fun L' hT' => by
            rw [slope_uniq g n hg hg1 hnf E x1 y1 L L' hs hT hT']
            exact eS) w hw hm
        | Or.inr hd2 =>
          exact sub_tan g n hg hg1 hnf hone E x1 y1 h1 hs (fun L' hT' => by
            rw [slope_uniq g n hg hg1 hnf E x1 y1 L L' hs hT hT']
            exact hd2) w hw hm
    | Or.inr ⟨ey, _⟩ =>
      have hx1 := TrivUnit.kelt3 g _ _ _ x1.2 y1.2 (CRing.one KR).2
      have hx2 := TrivUnit.kelt3 g _ _ _ x1.2 y2.2 (CRing.one KR).2
      have hP1 : PtE g E [x1.1, y1.1, (CRing.one KR).1] := ⟨⟨rfl, hx1, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
          | head => exact h1
          | tail _ h' => exact nomatch h'⟩
      have hP2 : PtE g E [x1.1, y2.1, (CRing.one KR).1] := ⟨⟨rfl, hx2, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
          | head => exact h2
          | tail _ h' => exact nomatch h'⟩
      have en : NegPt.negY g n hg hg1 E x1 y2 (CRing.one KR) = y1 := by
        rw [ey, opp_eq g n hg hg1 E x1 y1]
        exact TrivSub.neg_neg g n hg hg1 E x1 y1 (CRing.one KR)
      have hop : PropK g [x1.1, (NegPt.negY g n hg hg1 E x1 y2 (CRing.one KR)).1, (CRing.one KR).1]
          [x1.1, y1.1, (CRing.one KR).1] := by
        rw [en]
        exact PtCases.prop_refl g n hg hg1 _
      exact SubOpp.sub_opp g n hg hg1 hnf hone E hd x1 y1 (CRing.one KR) x1 y2 (CRing.one KR) w hP1 hP2 hw hm hop

end

end SubAffK

#print axioms SubAffK.opp_eq
#print axioms SubAffK.sub_affK
