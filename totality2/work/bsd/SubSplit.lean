/-
  bsd/SubSplit.lean — BSD goal T39F-E1e-5 (the subtraction identity reduced to affine points): SubId (bsd/TrivSub)
  follows from its affine case SubAff (both points with Z != 0), since the cases Z2 = 0 and Z1 = 0 are bsd/SubO.
    SubAff       the subtraction identity for points with Z1 != 0 and Z2 != 0
    sub_split    SubAff gives SubId
  Lean 4 core plus bsd/SubO. Proofs by hand.
-/
import bsd.SubO

namespace SubSplit
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- A list is empty or not. -/
theorem nil_or {α : Type} : ∀ l : List α, l = [] ∨ l ≠ []
  | [] => Or.inl rfl
  | _ :: _ => Or.inr (fun h => nomatch h)

/-- The subtraction identity at affine points. -/
def SubAff (E : WCurve) : Prop :=
  ∀ (X1 Y1 Z1 X2 Y2 Z2 : Kt g) (w : List QP), Z1.1 ≠ [] → Z2.1 ≠ [] →
    PtE g E [X1.1, Y1.1, Z1.1] → PtE g E [X2.1, Y2.1, Z2.1] → PtE g E w →
    MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w →
    MapsTo g (MapsAtO.cov E) (w ++ [X2.1, (NegPt.negY g n hg hg1 E X2 Y2 Z2).1, Z2.1]) [X1.1, Y1.1, Z1.1]

/-- **The affine case gives the subtraction identity.** -/
theorem sub_split (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (hA : SubAff g n hg hg1 E) :
    TrivSub.SubId g n hg hg1 E := by
  intro X1 Y1 Z1 X2 Y2 Z2 w hP1 hP2 hw hm
  match nil_or (Z2.1) with
  | Or.inl hz2 => exact SubO.sub_O2 g n hg hg1 hnf hone E X1 Y1 Z1 X2 Y2 Z2 w hP1 hP2 hw hm hz2
  | Or.inr hz2 =>
    match nil_or (Z1.1) with
    | Or.inl hz1 => exact SubO.sub_O1 g n hg hg1 hnf hone E hd X1 Y1 Z1 X2 Y2 Z2 w hP1 hP2 hw hm hz1
    | Or.inr hz1 => exact hA X1 Y1 Z1 X2 Y2 Z2 w hz1 hz2 hP1 hP2 hw hm

end

end SubSplit

#print axioms SubSplit.nil_or
#print axioms SubSplit.SubAff
#print axioms SubSplit.sub_split
