/-
  bsd/SubOpp.lean — BSD goal T39F-E1e-4 (the subtraction identity for opposite points): if P1 is proportional to -P2
  then (P1 + P2) + (-P2) = P1 for every representative: (-P2, P2) goes to O (bsd/MapsNegP for -P2 with
  -(-P2) = P2, bsd/TrivSub.neg_neg), so (P1, P2) goes to O (bsd/MapsIn1) and w is proportional to O; then (O, -P2) goes
  to -P2 (bsd/TrivUnit.unit_rep), hence (w, -P2) goes to -P2 (bsd/MapsIn1), which is proportional to P1.
    sub_opp      the statement
  Lean 4 core plus bsd/SubO. Proofs by hand.
-/
import bsd.SubO

namespace SubOpp
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr
  MapsScale TrivUnit

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **(P1 + P2) + (-P2) = P1 when P1 is proportional to -P2.** -/
theorem sub_opp (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X1 Y1 Z1 X2 Y2 Z2 : Kt g)
    (w : List QP) (hP1 : PtE g E [X1.1, Y1.1, Z1.1]) (hP2 : PtE g E [X2.1, Y2.1, Z2.1]) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w)
    (hop : PropK g [X2.1, (NegPt.negY g n hg hg1 E X2 Y2 Z2).1, Z2.1] [X1.1, Y1.1, Z1.1]) :
    MapsTo g (MapsAtO.cov E) (w ++ [X2.1, (NegPt.negY g n hg hg1 E X2 Y2 Z2).1, Z2.1]) [X1.1, Y1.1, Z1.1] := by
  have hpn := NegPt.neg_proj g n hg hg1 hnf E X2 Y2 Z2 hP2
  -- (-P2, P2) goes to O
  have mn := MapsNegP.maps_neg g n hg hg1 hnf hone E hd X2 (NegPt.negY g n hg hg1 E X2 Y2 Z2) Z2 hpn
  rw [TrivSub.neg_neg g n hg hg1 E X2 Y2 Z2] at mn
  -- (P1, P2) goes to O
  have m1 := MapsIn1.maps_in1 g n hg hg1 hnf X2 (NegPt.negY g n hg hg1 E X2 Y2 Z2) Z2 X1 Y1 Z1 [X2, Y2, Z2] rfl
    hpn.1.2.2 hP1.1.2.2 hop (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) mn
  have hOK : ∀ x, x ∈ OK g → KElt g x := kelt3 g _ _ _ (CRing.zero KR).2 (CRing.one KR).2 (CRing.zero KR).2
  have pw : PropK g w (OK g) :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w (OK g)
      (TrivSub.kelt_app g _ _ hP1.1.2.1 hP2.1.2.1) hw.1.2.1 hOK hm m1
  -- (w, -P2) goes to -P2
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  have mu := unit_rep g n hg hg1 hnf hone E X2.1 (NegPt.negY g n hg hg1 E X2 Y2 Z2).1 Z2.1 hpn
  have m2 := MapsIn1.maps_in1 g n hg hg1 hnf (CRing.zero KR) (CRing.one KR) (CRing.zero KR) W1 W2 W3
    [X2, NegPt.negY g n hg hg1 E X2 Y2 Z2, Z2] rfl ⟨kone g, List.Mem.tail _ (List.Mem.head _), hone⟩ hw.1.2.2
    (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ mu
  exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ _ [X1.1, Y1.1, Z1.1] hpn.1.2.1 hP1.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [W1, W2, W3, X2, NegPt.negY g n hg hg1 E X2 Y2 Z2, Z2] tup)
    m2 hop hP1.1.2.2

end

end SubOpp

#print axioms SubOpp.sub_opp
